import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7674521152677973508110) (lf 57349)) (node (lf 88859811120682653817520134) (lf 8855355973274968883224) (lf 7969930285327948841008) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 137998239006734) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020136461) (lf 3408225) (lf 738671705165398036) (lf 3020136461)) (node (lf 131403519221903) (lf 810733703155580956) (lf 131403519221903) (lf 131403519221903)) (node (lf 43435743043599) (lf 95665833705518) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 747687700647411739) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339626131) (lf 963857187447791646) (lf 936838887815544864) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 783713201815928862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 8265060179407863906358) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 1130522267014070342) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 123153758814275) (lf 8560081973902582349860) (lf 253979)) (node (lf 1564843) (lf 95662746484776) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1080976068271784012) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1062926485121400844) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 6789140487533087719438) (lf 2483134469)) (node (lf 57728185999397) (lf 1080947481909264408) (lf 8560181064089500958776) (lf 57728185999397)) (node (lf 98531217821735768159698950) (lf 963864884029227052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1130533258372415502) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154370575) (lf 3285391) (lf 7969741118750436147220) (lf 3154370575)) (node (lf 7583703087) (lf 918820090991411228) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 1008901982364893230) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 1130511269750145062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309060) (lf 107213927448620) (lf 972874282441244704) (lf 7822230220957885309060)) (node (lf 135802102669491) (lf 819742001921966110) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401685) (lf 100064014860342) (lf 5973401685) (lf 5973401685)) (node (lf 7986815033) (lf 1130537661385048152) (lf 7986815033) (lf 7986815033))) (node (node (lf 1302559) (lf 7084261376612771282968) (lf 8560226089090658467876) (lf 1302559)) (node (lf 4094009373) (lf 100063880069160) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 123153758814286) (lf 6510338079) (lf 6510338079)) (node (lf 3277079) (lf 7231871351402665394188) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 9002803819577788989454) (lf 2617368583)) (node (lf 59926403915789) (lf 85766739132444) (lf 9002902928456405270596) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 963864886579478572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047028777) (lf 1130537656821645332) (lf 7047028777) (lf 7047028777))) (node (node (lf 3288457229) (lf 3473791) (lf 9076843000750429503508) (lf 3288457229)) (node (lf 1466419) (lf 954848891231698972) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1008905279020531764) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074417) (lf 1130517867491098672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171548823) (lf 954868679756505152) (lf 1098986069003108384) (lf 118208171548823)) (node (lf 3825655861) (lf 918821193858514974) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509721) (lf 954868682575216704) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056435) (lf 639588115048153100) (lf 2056435) (lf 2056435))) (node (node (lf 53328528793625) (lf 8264916047727113371672) (lf 9076590809066900946982) (lf 53328528793625)) (node (lf 4228243487) (lf 8322089000) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 131949852065904) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490079) (lf 7969822179145682452492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10201645188) (lf 3359063) (lf 9076689875064563744782) (lf 10201645188)) (node (lf 8707709974640019669132) (lf 774704906270769180) (lf 9076861042636729712710) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 7896026214343152943150) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630988) (lf 138001057775648) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3422740499) (lf 918820090991370268) (lf 7969786155846221561878) (lf 3422740499)) (node (lf 93091568025198314593337364) (lf 1008893184392364062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1080962875072053300) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1130534360702631992) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 112163273277516) (lf 1071984262045827104) (lf 10330428900450345598996)) (node (lf 101717040857240) (lf 1080950780444147742) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810587) (lf 8322138184) (lf 1810587) (lf 1810587)) (node (lf 8523620417) (lf 7305577262904345001996) (lf 8523620417) (lf 8523620417))) (node (node (lf 1351717) (lf 7084369463003828371480) (lf 9076897053841562697766) (lf 1351717)) (node (lf 106115691389105) (lf 131949851967528) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990891) (lf 1130512367516958732) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 9076734909961325903884) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 792711602964267022) (lf 1138821)) (node (lf 819750800901554310) (lf 1008889885857792024) (lf 9076770958549554233392) (lf 819750800901554310)) (node (lf 97926681079912863791333380) (lf 819749698637578284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1130494775464869902) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3539297) (lf 972858889278324756) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 7822239228152575868956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 954858784151945262) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 1130504672546062372) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 13086818344) (lf 1071946878649925664) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 8855220868584682405918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 100063880265782) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 1130534361642156102) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1269899) (lf 6346382606463792283672) (lf 7674674287159932289060) (lf 1269899)) (node (lf 1466523) (lf 95665833492520) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 963882478899740748) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 6493992581253686394892) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 7969732108252646506510) (lf 4630814725)) (node (lf 10920940896786848227364) (lf 7084261378811794538524) (lf 8560262128882793775160) (lf 10920940896786848227364)) (node (lf 1035945575395639430) (lf 94566456295468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1130537656418992142) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794827) (lf 3252619) (lf 7969822183543728963604) (lf 43432789794827)) (node (lf 4362477609) (lf 1080949679992668188) (lf 4362477609) (lf 4362477609)) (node (lf 101553901350691461298487368) (lf 95665968349230) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584194665) (lf 1044926383417786406) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447000599) (lf 95665833664558) (lf 1107982273275625504) (lf 47832447000599)) (node (lf 135802102669463) (lf 7822284265248361283614) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 918839882334961728) (lf 5973401673) (lf 5973401673)) (node (lf 958521) (lf 1130534363923857512) (lf 958521) (lf 958521))) (node (node (lf 86441664369572614550798358) (lf 8855148807692109463576) (lf 9076734923155465437220) (lf 86441664369572614550798358)) (node (lf 12953559213) (lf 105558351282216) (lf 12953559213) (lf 12953559213)) (node (lf 8523604047) (lf 1008922873085821012) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 8707610877302113878028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 7969822180245194080270) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 963856087935942684) (lf 9002983993249698086980) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1080958476891324460) (lf 13758980235) (lf 13758980235)) (node (lf 15638249700) (lf 1130504671606538262) (lf 15638249700) (lf 15638249700))) (node (node (lf 5436219407) (lf 702645109250031640) (lf 891795194289324054) (lf 5436219407)) (node (lf 12282388627) (lf 963856090620674076) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 8265060178308352278580) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 1062946279485440048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488019) (lf 105561572532288) (lf 1044943972181000224) (lf 100615985488019)) (node (lf 3825655833) (lf 1080950779504345118) (lf 3825655833) (lf 3825655833)) (node (lf 119311374647448) (lf 1008911878103760960) (lf 119311374647448) (lf 119311374647448)) (node (lf 114852565098911132447113276) (lf 6789041407241773760524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 53328528777241) (lf 783709902878392344) (lf 7305793449980110340134) (lf 53328528777241)) (node (lf 12953575599) (lf 1080976068271767592) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 1130484879725854732) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227941) (lf 7674728317161321299980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1245316) (lf 3490135) (lf 9076734911060837531662) (lf 1245316)) (node (lf 26941189349391) (lf 783712101901647900) (lf 9076897076931306881104) (lf 26941189349391)) (node (lf 121510062301325) (lf 7527136368864564609070) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057873069) (lf 138001997414432) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 963856087936163868) (lf 8560181045397803286550) (lf 1220629)) (node (lf 101716973740181) (lf 6420241643651337650206) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 7822284278442500816950) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566517) (lf 1130512371275055172) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 8322138179) (lf 1099009158747635744) (lf 10268893333)) (node (lf 499763) (lf 94562832187432) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 116556554731592) (lf 1826971) (lf 1826971)) (node (lf 8389533793) (lf 7305586270103599759372) (lf 8389533793) (lf 8389533793))) (node (node (lf 88255274414891845003001860) (lf 819738703387082776) (lf 7969822198936891752496) (lf 88255274414891845003001860)) (node (lf 106115624304824) (lf 783720897994670124) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1130531059214909452) (lf 7315726437) (lf 7315726437)) (node (lf 3457325) (lf 9076770938758344933388) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 936826793187606542) (lf 1138823)) (node (lf 26940786663461) (lf 954846692208443416) (lf 7305793459875714990136) (lf 26940786663461)) (node (lf 1026937276964839618) (lf 7822284272944942678060) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 882790748645785614) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3178857) (lf 6125057704176870785044) (lf 112711552835717)) (node (lf 8781505959783715618958) (lf 819740902544556060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 95665833754670) (lf 1712209) (lf 1712209)) (node (lf 131957436268718) (lf 1062939682415673380) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 828753594659684384) (lf 99516339626117)) (node (lf 65424767508519) (lf 810734799177547806) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 8265105215404137693238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974965) (lf 1130531063778312272) (lf 974965) (lf 974965))) (node (node (lf 85837127663781805736280084) (lf 7526974227183351070744) (lf 7674728330355460833316) (lf 85837127663781805736280084)) (node (lf 2056347) (lf 1008905279020367912) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1080976069211586636) (lf 15101304989) (lf 15101304989)) (node (lf 3490065) (lf 7674584201973245181964) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1613957) (lf 3293511) (lf 9076536752677232869390) (lf 1613957)) (node (lf 11611234443) (lf 8264852999531353325596) (lf 9003056044246666379320) (lf 11611234443)) (node (lf 57729259987013) (lf 8265060173910305767468) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 792718756500865044) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 3416479) (lf 7969876226739257507860) (lf 96217938911367)) (node (lf 132503030849709) (lf 7896125283639350624284) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430988) (lf 7822284277342989189172) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722499121) (lf 1071947981182058534) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546408279848181778) (lf 98964502765620) (lf 1044936275599491104) (lf 84023517546408279848181778)) (node (lf 9076653869361651925158) (lf 864777998329970718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 954868679756595264) (lf 5973385289) (lf 5973385289)) (node (lf 860249) (lf 1130534364192292972) (lf 860249) (lf 860249))) (node (node (lf 999886538786652302) (lf 864774695634141208) (lf 9076770951952484466724) (lf 999886538786652302)) (node (lf 12684992669) (lf 105561438289960) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1008923972597448790) (lf 15101321375) (lf 15101321375)) (node (lf 3440925) (lf 7674638245168773726220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1630343) (lf 3490127) (lf 7305793436785970806798) (lf 1630343)) (node (lf 130304007577765) (lf 85770363011100) (lf 9076861041537218084932) (lf 130304007577765)) (node (lf 59928551710733) (lf 7527082325669036064814) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 1130522263792844822) (lf 7315742763) (lf 7315742763))) (node (node (lf 5436219425) (lf 83568118751256) (lf 1107967979624333334) (lf 5436219425)) (node (lf 31339638579237) (lf 85770363699228) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762089264516544363790356) (lf 8265096207105371308084) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919390896) (lf 1130537658700693552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551489900690) (lf 116553870278723) (lf 1044949469739221024) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 954849990743326750) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 112155421147208) (lf 761931) (lf 761931)) (node (lf 8523849841) (lf 7969633027961332547596) (lf 8523849841) (lf 8523849841))) (node (node (lf 6509830169) (lf 8264925054926368129048) (lf 8560181054193896308774) (lf 6509830169)) (node (lf 12819226783) (lf 1080980466318344232) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 738667312957390860) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 9002893890470824935436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11476770955) (lf 3359067) (lf 9076770939857856561166) (lf 11476770955)) (node (lf 61026049810471) (lf 8264925057125391384604) (lf 9076861052532334362712) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 8855301942174068244526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218402152620) (lf 138004279394336) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 9076843001849941131286) (lf 46732801187861)) (node (lf 103916265447573) (lf 7895981169550786134046) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 864791192469504054) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 1130531062973005892) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14563877015) (lf 1080980466318344259) (lf 6789149506826970382372) (lf 14563877015)) (node (lf 417835) (lf 1008900880973791272) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 117656200593480) (lf 2056395) (lf 2056395)) (node (lf 794689) (lf 747674506507845644) (lf 794689) (lf 794689))) (node (node (lf 1026919682631049378) (lf 864774699660869656) (lf 7969876242132420296752) (lf 1026919682631049378)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1071941932861472780) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 9076861010750892507148) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1098956382188863502) (lf 1204363)) (node (lf 57727649128487) (lf 8855446045267516456984) (lf 9002893914660080746552) (lf 57727649128487)) (node (lf 1630279) (lf 864785694911365164) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130522263255973902) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891447050372) (lf 3244397) (lf 7969732111551181389844) (lf 918828891447050372)) (node (lf 3288719405) (lf 8265006121918684200988) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 954858786970566702) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946281) (lf 792724804284579878) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822122132367603810436) (lf 107213927071788) (lf 1107976775717404704) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 810734802801426462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 1008906380411404342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974953) (lf 1130538760359821392) (lf 974953) (lf 974953))) (node (node (lf 990878240020267148) (lf 702645113075236888) (lf 7969885242734605287460) (lf 990878240020267148)) (node (lf 4362575901) (lf 100060793061416) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 1080981565829988430) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 8781388846397831544844) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 6789194530728616263694) (lf 11074183301)) (node (lf 59926672416811) (lf 783712100156768284) (lf 9076870042139403075640) (lf 59926672416811)) (node (lf 48933703852101) (lf 1080958476085739564) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1130517865612050452) (lf 1908841) (lf 1908841))) (node (node (lf 95668115988618) (lf 3359103) (lf 8560181044298291658772) (lf 95668115988618)) (node (lf 131953275027628) (lf 1008892084881047580) (lf 131953275027628) (lf 131953275027628)) (node (lf 16309199059) (lf 918833285130944564) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 1130504673351368752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615582834835) (lf 100064014393398) (lf 936856480001851424) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 86869740683294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 105561572622400) (lf 5973286937) (lf 5973286937)) (node (lf 1024123) (lf 1108019656671526939) (lf 1024123) (lf 1024123))) (node (node (lf 18144022470681) (lf 6420241640352802766872) (lf 6789194543922755797030) (lf 18144022470681)) (node (lf 8523358271) (lf 116553870278696) (lf 8523358271) (lf 8523358271)) (node (lf 6510288977) (lf 117656200904790) (lf 6510288977) (lf 6510288977)) (node (lf 3359007) (lf 9076590794773249785868) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 7674737325460087685134) (lf 11208417415)) (node (lf 6936768500368374268044) (lf 7527046286976412385308) (lf 9002983994349209714758) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 7084369475098456277038) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 90170355646496) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090458612383756) (lf 774704902311346204) (lf 9076536757075279380502) (lf 10035389090458612383756)) (node (lf 64325255864341) (lf 864777994169024542) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 963869284760207412) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 1130517868027969592) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143619768341) (lf 112163272900684) (lf 1062968266563715104) (lf 18143619768341)) (node (lf 106115288719541) (lf 963857190132301854) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 112158508154952) (lf 1827037) (lf 1827037)) (node (lf 1040481) (lf 9002650696090946486284) (lf 1040481) (lf 1040481))) (node (node (lf 1351843) (lf 7896017195049270280216) (lf 8781623047872106397734) (lf 1351843)) (node (lf 4362543153) (lf 117656066375720) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1130500272888872972) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 8707754992490189996044) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155085) (lf 3490139) (lf 9076861011850404134926) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 810733699665920028) (lf 9076897090125446414440) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 95662746697774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994217999302828) (lf 135247849324571) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 83418980840616371656237060) (lf 864777994370547742) (lf 792723697592205344) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 6715398556030482104350) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1080963973643829302) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007061) (lf 117656066375747) (lf 9076545771971115532324) (lf 119309428007061)) (node (lf 1548459) (lf 819750793317302312) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 131949851967560) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 891789696731185164) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 1080947480969412632) (lf 8560181059691454447664) (lf 1368103)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1130537656284774412) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 6051207674188580175886) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 7969669057857863204878) (lf 155655)) (node (lf 88859811120685952352403462) (lf 918817895189413912) (lf 8560262124484747264048) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 7896026213243641315372) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 738675560569667598) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167620109) (lf 3473761) (lf 792714901499150356) (lf 5167620109)) (node (lf 96218744414351) (lf 810733703289798684) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232104501263) (lf 95665967923246) (lf 52232104501263) (lf 52232104501263)) (node (lf 61030076637231) (lf 747687708499165220) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117108525670547) (lf 86869740642334) (lf 972867685371379744) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 7822203200455068467230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 918834387863830582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 1130531063107223622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286299) (lf 131949717749827) (lf 9002803831672416895012) (lf 1286299)) (node (lf 1564827) (lf 963865983540641832) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 112158508171340) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 1098955282677235724) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 7231862345302922264590) (lf 4630618117)) (node (lf 57728186064937) (lf 83571340443672) (lf 7969930289725995352120) (lf 57728186064937)) (node (lf 126458200121538) (lf 1008900880974020652) (lf 126458200121538) (lf 126458200121538)) (node (lf 16040927463) (lf 1071934784021946382) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 3309935) (lf 8560036929110215540756) (lf 5301854223)) (node (lf 3288703017) (lf 85767142047772) (lf 3288703017) (lf 3288703017)) (node (lf 6510223437) (lf 1008901982499110958) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913457) (lf 1130512369261789222) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 107213927465004) (lf 1044931877552914464) (lf 1237015)) (node (lf 135802505339063) (lf 819742002056183838) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106603545) (lf 1008911876090298432) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986683961) (lf 1130538760896692312) (lf 7986683961) (lf 7986683961))) (node (node (lf 18144022421519) (lf 7526983234382605828120) (lf 8707800041680603316260) (lf 18144022421519)) (node (lf 8389107757) (lf 100064014286888) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 131949717749838) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 9076590795872761413646) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 918820090991149084) (lf 9076689904751377694788) (lf 90671650296583557193433100)) (node (lf 12101460473106039095364) (lf 963864886713696300) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 108807456308923179341512744) (lf 137998775877654) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435940877) (lf 3506559) (lf 9076861015148939018260) (lf 5435940877)) (node (lf 3691421747) (lf 954848891365916700) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 1080962874132201524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507191877809) (lf 1130522265537675312) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834823) (lf 963875879145463872) (lf 1107993268392067104) (lf 100615582834823)) (node (lf 4362543159) (lf 954849988058923038) (lf 4362543159) (lf 4362543159)) (node (lf 123709622493337) (lf 963875881695756352) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056427) (lf 6051171644292049518604) (lf 2056427) (lf 2056427))) (node (node (lf 4362346527) (lf 8855211858086892765208) (lf 7674674288259443916838) (lf 4362346527)) (node (lf 8523341871) (lf 8456306728) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976714764496) (lf 698136016963354636) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522847) (lf 8560117989505461846028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1097860) (lf 3408215) (lf 7969930266636251168782) (lf 1097860)) (node (lf 8707709976289488437388) (lf 6641611578635998052380) (lf 9076897071433748742214) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 8264961095818015064110) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623630630956) (lf 107762541953056) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 918841536836894748) (lf 7674674279463350894614) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 1080950779504033822) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002018649834406084) (lf 98964503232564) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566579) (lf 1130537659237564472) (lf 8389566579) (lf 8389566579))) (node (node (lf 84628054252200188107210772) (lf 112158642372675) (lf 1099005860212703264) (lf 84628054252200188107210772)) (node (lf 105565532897432) (lf 86869875327006) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827027) (lf 8456355912) (lf 1827027) (lf 1827027)) (node (lf 1024113) (lf 7674512144379207122956) (lf 1024113) (lf 1024113))) (node (node (lf 29140078370853) (lf 819738699897421848) (lf 7231952435987167510576) (lf 29140078370853)) (node (lf 106115557171377) (lf 8456732712) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925283) (lf 936833944040112140) (lf 1925283) (lf 1925283)) (node (lf 3375405) (lf 8560262104693537964044) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 828740400520101902) (lf 1204357)) (node (lf 1035923583015338118) (lf 1080947480969461784) (lf 9076861030542101807152) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 864785691287486508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 792718756098211854) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 3162467) (lf 1044916484389994516) (lf 112710479093899)) (node (lf 8781505959783715651750) (lf 7896026204447548293148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364581849158054887438) (lf 963865983540903982) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 131957436268774) (lf 882795697320525860) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 99516071190661) (lf 112163272884264) (lf 1098968476816801824) (lf 99516071190661)) (node (lf 1499191) (lf 783713204902936606) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 100064014483510) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1130537660177088582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286173) (lf 6420169582758764707864) (lf 8560118002699601379364) (lf 1286173)) (node (lf 2056371) (lf 95665967710248) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1008918475039309900) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 6789140486433576091660) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1155205) (lf 3211591) (lf 8560027918612425900046) (lf 1155205)) (node (lf 1400875) (lf 7526983236581629083676) (lf 9002983986652628320312) (lf 1400875)) (node (lf 1035945575395639430) (lf 918828887218683948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1130538755930636302) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863536651) (lf 3449251) (lf 8560117993903508357140) (lf 43433863536651)) (node (lf 7583703081) (lf 85770229055516) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353741) (lf 8264961099116549947444) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 1130531060959739942) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447049751) (lf 107214061666350) (lf 882806686598234144) (lf 47832447049751)) (node (lf 135801968418983) (lf 8265006123018195828766) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106505241) (lf 7822338327135587500096) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852597337) (lf 1130537662458789992) (lf 7852597337) (lf 7852597337))) (node (node (lf 86441664369572614550798350) (lf 711652312329994264) (lf 8560262117887677497380) (lf 86441664369572614550798350)) (node (lf 12953559197) (lf 954868679756480552) (lf 12953559197) (lf 12953559197)) (node (lf 6375989279) (lf 1080980467123880020) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 6789194529629104635916) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1171591) (lf 3408207) (lf 8560117990604973473806) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 1008892084880736284) (lf 9076770969544670511172) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 1080958477025542188) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16108036326) (lf 1130511268676403222) (lf 16108036326) (lf 16108036326))) (node (node (lf 3288604685) (lf 864774695835664408) (lf 972859988789952534) (lf 3288604685)) (node (lf 16308953267) (lf 1008892086760243228) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 963869282075787316) (lf 64327403610133) (lf 64327403610133)) (node (lf 132506789224625) (lf 1130533260654116912) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782145171) (lf 107215269642304) (lf 1062958370958917664) (lf 118209782145171)) (node (lf 4362543157) (lf 86869740732446) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687640) (lf 1080969472007602240) (lf 123159866687640) (lf 123159866687640)) (node (lf 8523800687) (lf 7231763265011608305676) (lf 8523800687) (lf 8523800687))) (node (node (lf 4362346525) (lf 7527055291976643887128) (lf 7969876236634862157862) (lf 4362346525)) (node (lf 12953575583) (lf 131948912164904) (lf 12953575583) (lf 12953575583)) (node (lf 123709958062288) (lf 85221546655756) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260709) (lf 7969876222341210996748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1138699) (lf 3539287) (lf 8560262105793049591822) (lf 1138699)) (node (lf 26941189316623) (lf 7527055294175667142684) (lf 8781695132953935151192) (lf 26941189316623)) (node (lf 130306155323533) (lf 864786791201767470) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823917) (lf 114359611818016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29139004497941) (lf 1080949679992627228) (lf 7969930271034297679894) (lf 29139004497941)) (node (lf 134702591025331) (lf 7084324430306089467934) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 7896071254737473241142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 1130517868833275972) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462613) (lf 13087244366) (lf 1108016358136594464) (lf 101715094462613)) (node (lf 499755) (lf 918828887084204072) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 116556688949320) (lf 1728715) (lf 1728715)) (node (lf 8389402689) (lf 7969669056758351577100) (lf 8389402689) (lf 8389402689))) (node (node (lf 99517413499013) (lf 819738703521300504) (lf 8560118009296671146032) (lf 99517413499013)) (node (lf 106115624304816) (lf 7527055302971760164908) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852597349) (lf 1062926485121359884) (lf 7852597349) (lf 7852597349)) (node (lf 3506477) (lf 8707908114877520871436) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 972855590743441422) (lf 1204359)) (node (lf 31338833174565) (lf 954846692342661144) (lf 7674728341350577111096) (lf 31338833174565)) (node (lf 954875284410613892) (lf 8265006130714777223212) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944167) (lf 1130511268139532302) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 3211625) (lf 7231862348601457147924) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 7527136358968959959068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 95665967972398) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436235950) (lf 1071946881670430756) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 891803990382395424) (lf 117108525670533)) (node (lf 65424767508503) (lf 7822230222052832739358) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 8855401025763917086774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913385) (lf 1130533262801600592) (lf 7986913385) (lf 7986913385))) (node (node (lf 85837127663781805736280076) (lf 702645109988229144) (lf 8560172045895129923620) (lf 85837127663781805736280076)) (node (lf 9224227824150015983770) (lf 98964368425000) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 112158642765900) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 7969732107153134878732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 6789149494732342476814) (lf 10000375941)) (node (lf 11745452171) (lf 8855148809891132719132) (lf 9076843020541638803512) (lf 11745452171)) (node (lf 48933703852103) (lf 8855355984270085161004) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 1130504671472320532) (lf 16577781927) (lf 16577781927))) (node (node (lf 783713206178758790) (lf 3441021) (lf 8560172037099036901396) (lf 783713206178758790)) (node (lf 132504104607919) (lf 8265060165114212745244) (lf 132504104607919) (lf 132504104607919)) (node (lf 16107962577) (lf 8265006135112823734324) (lf 16107962577) (lf 16107962577)) (node (lf 7584161873) (lf 1130534359494672422) (lf 7584161873) (lf 7584161873))) (node (node (lf 84023517546404981246148614) (lf 864791188510081078) (lf 1098979471933243424) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 918821190503039006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 1008911876090347584) (lf 48933972287513) (lf 48933972287513)) (node (lf 860217) (lf 1130537662727225452) (lf 860217) (lf 860217))) (node (node (lf 999903581552459926) (lf 963853888912687128) (lf 9076843009546522525732) (lf 999903581552459926)) (node (lf 1564735) (lf 105561572507688) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1008923972731666518) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 7969786150348663422988) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 7674728318260832927758) (lf 10134610055)) (node (lf 103915728511117) (lf 6420241642551826022428) (lf 9002947965552190685254) (lf 103915728511117)) (node (lf 59928820162629) (lf 7896017207143898185774) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130531059885998102) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225005489071439884) (lf 83571205759000) (lf 7305649325995941199894) (lf 1225005489071439884)) (node (lf 31339638579221) (lf 774706000279437342) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632852) (lf 954862085371232308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367650955440) (lf 1130538758212337712) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7896026202252887867526) (lf 8322089027) (lf 1098992666072973344) (lf 7896026202252887867526)) (node (lf 4362543145) (lf 954849990877544478) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 954875276826345544) (lf 778323) (lf 778323)) (node (lf 8523849825) (lf 8559928838321111941132) (lf 8523849825) (lf 8523849825))) (node (node (lf 6510092321) (lf 8855220865286147522584) (lf 7969930279830390702118) (lf 6510092321)) (node (lf 864796144030826654) (lf 116556554731560) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 747682759690207244) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 9076680866765797359628) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476787339) (lf 3391835) (lf 8781695092272004923406) (lf 11476787339)) (node (lf 61026049777679) (lf 8855220867485170778140) (lf 9076897081329353392216) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 864786794288775214) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 138004547862560) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83417800140907063963435012) (lf 878296495940796446) (lf 9076861016248450646038) (lf 83417800140907063963435012)) (node (lf 134702859493557) (lf 8264916051025648255006) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 918834384642572342) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416484532) (lf 1062957274601717828) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 119309428007063) (lf 116556554731587) (lf 7305658340891777351716) (lf 119309428007063)) (node (lf 94905178124558540946620442) (lf 1080958476085461032) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 123153624596552) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 792710503452639244) (lf 3162371) (lf 3162371))) (node (node (lf 1026915284114751620) (lf 864774699795087384) (lf 8560172052492199690288) (lf 1026915284114751620)) (node (lf 581699) (lf 8855220876281263800364) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1130534357749841932) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 9076897039547911536652) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1107963581577822222) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1008889887736987672) (lf 9076680890955053170744) (lf 57728185999399)) (node (lf 47834058006599) (lf 918828887084433452) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1044920335231418382) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828892453707914) (lf 3309933) (lf 8560027921910960783380) (lf 918828892453707914)) (node (lf 62125695688749) (lf 8855301932278463594524) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 8855401021365870575662) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211053) (lf 1130500274633703462) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230220957885309074) (lf 1008900885470511148) (lf 882802288551657504) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 819741998432305182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1008906380545622070) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974937) (lf 1130531064315183192) (lf 974937) (lf 974937))) (node (node (lf 990895282651873428) (lf 702645113209454616) (lf 8560181053094384680996) (lf 990895282651873428)) (node (lf 4094074925) (lf 963870381587218472) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 117656066375758) (lf 6510338135) (lf 6510338135)) (node (lf 3293461) (lf 9002749775282748817420) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 7305703364793423233038) (lf 13221666949)) (node (lf 26941055082509) (lf 810733698323644444) (lf 9076897063737167347768) (lf 26941055082509)) (node (lf 57729796874309) (lf 94566322126892) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 1130522263658627092) (lf 7584161865) (lf 7584161865))) (node (node (lf 95668115988614) (lf 3383707) (lf 9002902902068126203924) (lf 95668115988614)) (node (lf 1080969475564880044) (lf 1080949679992717340) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295916691) (lf 98961281581108) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 882802294390292528) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118207768879251) (lf 105557948653632) (lf 972885277557686304) (lf 118207768879251)) (node (lf 1515577) (lf 86869874901022) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 8265096213702441074752) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 1108019657007087732) (lf 1040507) (lf 1040507))) (node (node (lf 2214846493) (lf 7527046284777389129752) (lf 7305703377987562766374) (lf 2214846493)) (node (lf 4228309039) (lf 117653516124200) (lf 4228309039) (lf 4228309039)) (node (lf 53332287299617) (lf 1080987064193646688) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408159) (lf 7231952416195958210572) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 7969885230639977381902) (lf 13355901063)) (node (lf 8707709976289488486564) (lf 7895981168451274506268) (lf 9076770970644182138950) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 819750794525327406) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 137999849668640) (lf 1941613) (lf 1941613))) (node (node (lf 1225023082331373582) (lf 878296495806578716) (lf 6494001593950499291158) (lf 1225023082331373582)) (node (lf 64324987297813) (lf 86866250760222) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1008905280899776564) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 1130522266074546232) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 954875276826345539) (lf 1071975465952673824) (lf 31337759301653)) (node (lf 101717107974297) (lf 1008893186271871006) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810643) (lf 112158642372680) (lf 1810643) (lf 1810643)) (node (lf 1040449) (lf 9076437672385918910476) (lf 1040449) (lf 1040449))) (node (node (lf 1368227) (lf 8264952076524132401176) (lf 9076770953051996094502) (lf 1368227)) (node (lf 4362543137) (lf 117656200593448) (lf 4362543137) (lf 4362543137)) (node (lf 1925351) (lf 882790748511567884) (lf 1925351) (lf 1925351)) (node (lf 3375401) (lf 9002902897670079692812) (lf 3375401) (lf 3375401)))) (node (node (node (lf 3020005387) (lf 3539291) (lf 9003083042754686468110) (lf 3020005387)) (node (lf 91277957943850287122137102) (lf 810733700068573212) (lf 9076870070726705397868) (lf 91277957943850287122137102)) (node (lf 61028331806791) (lf 954858784151896110) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 135250333057056) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 86866250981406) (lf 828752495148040224) (lf 86321931657363)) (node (lf 134702859460773) (lf 7084333437505344225310) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641372183) (lf 100063880216630) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986896983) (lf 1130537660042870852) (lf 7986896983) (lf 7986896983))) (node (node (lf 14564139161) (lf 117656200593475) (lf 6789194542823244169252) (lf 14564139161)) (node (lf 1548443) (lf 864786790262095912) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 8456732744) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 936825693675978764) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 83571205799960) (lf 8707755012281399296048) (lf 30239724216359)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1130538755796418572) (lf 6778560549) (lf 6778560549)) (node (lf 3424565) (lf 6124994650483552600078) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 9076473702282449567758) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 918817895323631640) (lf 8707836077074692112432) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 8264961094718503436332) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 738668412469018638) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 3490145) (lf 882786895388737556) (lf 5167751181)) (node (lf 131403384938639) (lf 819740898920677404) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 7822338317239982850094) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 747687706351681572) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 86321931657349) (lf 86869874860062) (lf 1044925280483049504) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 963870381587415094) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928259798) (lf 1062958374113345606) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302683) (lf 8456732739) (lf 9076590807967389319204) (lf 1302683)) (node (lf 2056383) (lf 1008901980485435432) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 112158642389068) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 1107962482066194444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 7305649321597894688782) (lf 2483200005)) (node (lf 10920724719606218145828) (lf 711654505716105244) (lf 8560226100085774745656) (lf 10920724719606218145828)) (node (lf 117661100425350) (lf 1080958476085690412) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577798375) (lf 1071941932995690510) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3342703) (lf 7231952420594004721684) (lf 5301985295)) (node (lf 4362477613) (lf 954848888547246108) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 1080959576402952238) (lf 6510223433) (lf 6510223433)) (node (lf 7584211025) (lf 1130517866820010022) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238650343447) (lf 864786790463569966) (lf 1062946276330831904) (lf 30238650343447)) (node (lf 101717107859607) (lf 7527136360068471586846) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 105561438355520) (lf 53332287348809) (lf 53332287348809)) (node (lf 958569) (lf 1130533264412213352) (lf 958569) (lf 958569))) (node (node (lf 86440483642843358226989070) (lf 711652309242986520) (lf 8781587017975575740452) (lf 86440483642843358226989070)) (node (lf 8389107741) (lf 105557948629032) (lf 8389107741) (lf 8389107741)) (node (lf 8523604055) (lf 8456732750) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 7969741114352389636108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 7305739393590442262542) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 85767141785628) (lf 9002947964452679057476) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 1008900882853265452) (lf 5302231115) (lf 5302231115)) (node (lf 131957033582820) (lf 1130494776001740822) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288604687) (lf 3539327) (lf 738672804677025814) (lf 3288604687)) (node (lf 12282405043) (lf 8855401011470265925660) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 98964368588852) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1044931880975925296) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879239) (lf 105561438314560) (lf 936857579513495584) (lf 118207768879239)) (node (lf 31339772715033) (lf 963857187447881758) (lf 31339772715033) (lf 31339772715033)) (node (lf 123159866687700) (lf 963875881829974080) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389566573) (lf 6124958620587021942796) (lf 8389566573) (lf 8389566573))) (node (node (lf 6509830175) (lf 774702707113295896) (lf 8560118003799113007142) (lf 6509830175)) (node (lf 8523341855) (lf 954875276826345512) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764496) (lf 1130481581190922252) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178789) (lf 9076626823570268815372) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10201645188) (lf 3424599) (lf 8560226076996030562318) (lf 10201645188)) (node (lf 1433647) (lf 6715398554930970476572) (lf 9003056057440805912656) (lf 1433647)) (node (lf 130306155323589) (lf 819750798014988334) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 138001863180320) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 85767142006812) (lf 7969876227838769135638) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 86869740421150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 864791188845625398) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679221) (lf 1130538758749208632) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573028833030774806) (lf 112163273293900) (lf 1108013059601661984) (lf 10330573028833030774806)) (node (lf 105565532881048) (lf 783720896249823272) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 1008922871206674504) (lf 1827019) (lf 1827019)) (node (lf 1024097) (lf 6493929530858903093260) (lf 1024097) (lf 1024097))) (node (node (lf 88255274414894044227608610) (lf 819738700300075032) (lf 7305739412282139934768) (lf 88255274414894044227608610)) (node (lf 869299194305118384) (lf 6715398563727063498796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 1130517865075179532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 8707836057283482812428) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 882783596853854222) (lf 1335429)) (node (lf 1035927981061849222) (lf 83571205849112) (lf 9076870037741356564528) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 7527136367765052981292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 1130500273023090702) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3228003) (lf 1098959680723746836) (lf 95118293049477)) (node (lf 8781442908838841073806) (lf 8264961085922410414108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 1008901980485697582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080995317913796782) (lf 936838892849070116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235077) (lf 8322048040) (lf 1107975676205760544) (lf 117108257235077)) (node (lf 31339772796951) (lf 783713205037154334) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 8265096208204882935862) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 1130538759688732742) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 18143888187405) (lf 7084252369413516525592) (lf 9002839860469435924516) (lf 18143888187405)) (node (lf 1400987) (lf 864790088797028392) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1008918475173527628) (lf 15101305045) (lf 15101305045)) (node (lf 3440913) (lf 7231862344203410636812) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1220741) (lf 3227975) (lf 8781388847497343172622) (lf 1220741)) (node (lf 3154485291) (lf 711654508266242076) (lf 9076770962947600744504) (lf 3154485291)) (node (lf 44535120453701) (lf 7822338316140471222316) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1130493676355878932) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863667727) (lf 3187075) (lf 9002839851673342902292) (lf 43433863667727)) (node (lf 7583834161) (lf 85770363273244) (lf 7583834161) (lf 7583834161)) (node (lf 15034097868) (lf 819754096549871668) (lf 15034097868) (lf 15034097868)) (node (lf 62129722695729) (lf 1062940781927301158) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84022336846697872777953286) (lf 98960878886964) (lf 891813885987192864) (lf 84022336846697872777953286)) (node (lf 135801968320663) (lf 8855301933377975222302) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 918839885421969472) (lf 5973401625) (lf 5973401625)) (node (lf 7852597305) (lf 1130538761970434152) (lf 7852597305) (lf 7852597305))) (node (node (lf 86441664369572064459407374) (lf 711652312464211992) (lf 8707836070477622345764) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 1008911876090232872) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1080980467258097748) (lf 8523603999) (lf 8523603999)) (node (lf 3375389) (lf 7231916387398939181068) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3440975) (lf 9002839848374808018958) (lf 1237127)) (node (lf 97318390292621) (lf 1080949679992406044) (lf 9003056050843736145988) (lf 97318390292621)) (node (lf 1679437) (lf 94566456721452) (lf 1679437) (lf 1679437)) (node (lf 16108036324) (lf 1130512368188047382) (lf 16108036324) (lf 16108036324))) (node (node (lf 5436088333) (lf 83567716098072) (lf 1044917583901622294) (lf 5436088333)) (node (lf 8929043885775664726162) (lf 1008892086894460956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1008905279020580916) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 1071953478740197424) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 100615985488007) (lf 112155286896707) (lf 1098987168514752544) (lf 100615985488007)) (node (lf 31339638497305) (lf 86869874950174) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 1080969472141819968) (lf 778333) (lf 778333)) (node (lf 115457101795695841518534718) (lf 7305550241306580729868) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509830173) (lf 783709903281045528) (lf 8560172046994641551398) (lf 6509830173)) (node (lf 12819292335) (lf 8322138152) (lf 12819292335) (lf 12819292335)) (node (lf 123709823844560) (lf 137998104789004) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309861) (lf 8560172032700990390284) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3178841) (lf 8781623034677966864398) (lf 1006739467)) (node (lf 61026184060967) (lf 7822203199355556839452) (lf 9003056061838852423768) (lf 61026184060967)) (node (lf 130305886822541) (lf 7822284274044454305838) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 138003205521440) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46731190542357) (lf 85770229014556) (lf 8560262110191096102934) (lf 46731190542357)) (node (lf 134702322573477) (lf 774706002158518302) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 8265006136212335362102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 1130522266879852612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119307280507029) (lf 8456355907) (lf 1108019656671526944) (lf 119307280507029)) (node (lf 516147) (lf 94563234840616) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1008923970718318664) (lf 2056403) (lf 2056403)) (node (lf 925793) (lf 9076473701182937939980) (lf 925793) (lf 925793))) (node (node (lf 125906229502117) (lf 8265006119719660945432) (lf 9002839867066505691184) (lf 125906229502117)) (node (lf 106115624272048) (lf 783720898397323308) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258181) (lf 1062934733606715404) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 9003056020057410568204) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1044913185855111182) (lf 1335431)) (node (lf 57727112241189) (lf 963853891463200792) (lf 7969876246530466807864) (lf 57727112241189)) (node (lf 1026932878448541828) (lf 8855301941074556616748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3178861) (lf 7305649324896429572116) (lf 774704907278172292)) (node (lf 1450033) (lf 864776895597117468) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 8265096203806836424750) (lf 53331750412365) (lf 53331750412365)) (node (lf 131407344877742) (lf 1098968476816801819) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 972868784883023904) (lf 117110136348821)) (node (lf 65424633159703) (lf 8264952079822667284510) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 963870384137617462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913369) (lf 1130534362313244752) (lf 7986913369) (lf 7986913369))) (node (node (lf 85837127663780156267462668) (lf 8264843990133075312664) (lf 9076680879959936892964) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 864791188308672552) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 116556554731598) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 8560027917512914272268) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 7305658328797149446158) (lf 11074117765)) (node (lf 1417261) (lf 711654511487467548) (lf 9076861034940148318264) (lf 1417261)) (node (lf 57729796874311) (lf 918828890439909420) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 891797948303196180) (lf 15503777959) (lf 15503777959))) (node (node (lf 86871016292486) (lf 3473789) (lf 9076680871163843870740) (lf 86871016292486)) (node (lf 132504104607917) (lf 918820094212669468) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 864790092823658548) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 1130537658029604902) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546408279848181766) (lf 100060390514742) (lf 1107986671322202144) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 86866653675550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 1080969471202017344) (lf 5973385241) (lf 5973385241)) (node (lf 729145) (lf 1130537662861443182) (lf 729145) (lf 729145))) (node (node (lf 999903581552459918) (lf 1008889885857480728) (lf 9076861023945032040484) (lf 999903581552459918)) (node (lf 4362592303) (lf 112155286896680) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1080981566635507798) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 8560081960708442816524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 7969876223440722624526) (lf 11208351879)) (node (lf 103915460010125) (lf 6715389547731715719196) (lf 8560262136579375169606) (lf 103915460010125)) (node (lf 44535388872717) (lf 810743598760230958) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1130534358420930582) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023081257484300) (lf 83571339976728) (lf 7674584207470803320854) (lf 1225023081257484300)) (node (lf 31339638464533) (lf 783713199668396062) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 954862085505450036) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085497268139327664) (lf 1130511270958104632) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7896026205551489900678) (lf 8456306755) (lf 1107999865461932064) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 8855401012569777553438) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 1008918473160097864) (lf 778315) (lf 778315)) (node (lf 8523849793) (lf 8707502790911056789516) (lf 8523849793) (lf 8523849793))) (node (node (lf 303139) (lf 783709906368053272) (lf 8560226090190170095654) (lf 303139)) (node (lf 1581121) (lf 1008923970718318632) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130494775330652172) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 7969885229540465754124) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13624270987) (lf 3440987) (lf 9003056021156922195982) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 783712105391308828) (lf 9076861061328427384936) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 864786794422992942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994218401956012) (lf 138004682096672) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 83418980732527781374738436) (lf 810734798842003486) (lf 9076897045045469675542) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 774706005648179230) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 100060793208886) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 1130533261996294212) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416393365) (lf 116561319788628) (lf 7674593222366639472676) (lf 12416393365)) (node (lf 1564861) (lf 94566321848360) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 123153758814280) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 828739301008474124) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682161262724) (lf 918817891968155672) (lf 8707746005082144538672) (lf 1026919682161262724)) (node (lf 614467) (lf 783720901484331052) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1098963530625744908) (lf 7315693605) (lf 7315693605)) (node (lf 3522863) (lf 6051198666989325418510) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 6125057700878335901710) (lf 1089541)) (node (lf 31339370061861) (lf 1008889887871205400) (lf 7674737348549831868472) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 94563235069996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 1130531059349127182) (lf 7986798663) (lf 7986798663))) (node (node (lf 918828892453707908) (lf 3162479) (lf 7231871355800711905300) (lf 918828892453707908)) (node (lf 3288719401) (lf 864776898684125212) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 963865986091106350) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946257) (lf 1130504672680280102) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 1080971124496269356) (lf 891809487940616224) (lf 7822230218758660702340)) (node (lf 93696104730988573316399126) (lf 7896026205547059920926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1080963974449463350) (lf 1777753) (lf 1777753)) (node (lf 974905) (lf 1130533263338471512) (lf 974905) (lf 974905))) (node (node (lf 990895282651873420) (lf 6346391613663047041048) (lf 9076689887159191650340) (lf 990895282651873420)) (node (lf 4094074909) (lf 1008906378532012072) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 117656200593486) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 9076536751577721241612) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 7674638246268285353998) (lf 13221798021)) (node (lf 59926672416805) (lf 819740897712603164) (lf 7674737355146901635140) (lf 59926672416805)) (node (lf 57730333745221) (lf 954857687324721196) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161833) (lf 1044920335634071572) (lf 7584161833) (lf 7584161833))) (node (node (lf 783713206178758790) (lf 3408255) (lf 9076689878363098628116) (lf 783713206178758790)) (node (lf 131954281685166) (lf 85770229104668) (lf 131954281685166) (lf 131954281685166)) (node (lf 16309215443) (lf 954862082686779444) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107185) (lf 1130511270421233712) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421443301511) (lf 918839882200670272) (lf 1044942872669356064) (lf 87421443301511)) (node (lf 31339772813353) (lf 918821190637289502) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 8855392024062220468288) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007731) (lf 1130538762775740532) (lf 1007731) (lf 1007731))) (node (node (lf 53328528793629) (lf 774702704026288152) (lf 7969786164642314584102) (lf 53328528793629)) (node (lf 4228309023) (lf 123151745351720) (lf 4228309023) (lf 4228309023)) (node (lf 106389051217826615441096736) (lf 1080987064327864416) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440927) (lf 7305739392490930634764) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 8560181040999756775438) (lf 13356032135)) (node (lf 8707655931444491223180) (lf 8264916049926136627228) (lf 9003056051943247773766) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 7527091332868290822190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 96767425511456) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225023082331373580) (lf 864776894858919964) (lf 7969741119849947774998) (lf 1225023082331373580)) (node (lf 93089501971846011145191444) (lf 86866653413406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 1008905281033994292) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 1130531062167699512) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945346069) (lf 1080976073842098252) (lf 1098997064119549984) (lf 48929945346069)) (node (lf 106115288719513) (lf 1008893186406088734) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810635) (lf 117653516173384) (lf 1810635) (lf 1810635)) (node (lf 8523751521) (lf 666609712812425228) (lf 8523751521) (lf 8523751521))) (node (node (lf 1400995) (lf 810731504132325400) (lf 9076843010646034153510) (lf 1400995)) (node (lf 4362477601) (lf 123153624596520) (lf 4362477601) (lf 4362477601)) (node (lf 1990887) (lf 1130511268005314572) (lf 1990887) (lf 1990887)) (node (lf 3408169) (lf 9076689873965052117004) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42333143932939) (lf 3318163) (lf 9076870019049658892302) (lf 42333143932939)) (node (lf 97318524477583) (lf 7822230220953321111580) (lf 9076897092324469669996) (lf 97318524477583)) (node (lf 44535523106831) (lf 963865983540854830) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 135248185573408) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190675) (lf 918821190502998046) (lf 882795691481792544) (lf 99516071190675)) (node (lf 134702322458773) (lf 783713201413275678) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 100064014434358) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 1130538759554515012) (lf 8523800663) (lf 8523800663))) (node (node (lf 972878684850667668) (lf 123153624596515) (lf 7674638258362913259556) (lf 972878684850667668)) (node (lf 2056381) (lf 95662343831592) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 963882476215320652) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 972854491231813644) (lf 3326211) (lf 3326211))) (node (node (lf 56628540153895) (lf 83571340017688) (lf 9002902917461288992816) (lf 56628540153895)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1130485979371716622) (lf 15906709733) (lf 15906709733)) (node (lf 3473717) (lf 6493929531958414721038) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 738668406630514702) (lf 1106053)) (node (lf 127005875364007) (lf 954846689524039704) (lf 8781623053369664536624) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 819749698503360556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 747682759824424974) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3514795) (lf 891794094777696276) (lf 42334217805837)) (node (lf 131404458745999) (lf 7527091322972686172188) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 8855355985369596788782) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110620845065368920025317422) (lf 792723704772952100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339658901) (lf 94568939094056) (lf 1062939679260966944) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1008906378532208694) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928259766) (lf 1130533262130511942) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1269907) (lf 5829873772398985314328) (lf 7305739405685070168100) (lf 1269907)) (node (lf 1466539) (lf 1080959575597105192) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 963882478765523020) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 6125057699778824273932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 7674584203072756809742) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 6346391615862070296604) (lf 9076734934150581715000) (lf 10920940896786378440740)) (node (lf 126457193447558) (lf 94566322077740) (lf 126457193447558) (lf 126457193447558)) (node (lf 15638257863) (lf 1130534357884059662) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603750411) (lf 3482023) (lf 7305739396888977145876) (lf 25840603750411)) (node (lf 7583703085) (lf 963856087936204828) (lf 7583703085) (lf 7583703085)) (node (lf 7584096337) (lf 1080959576537169966) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 1130522264866586662) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836387863) (lf 918841538044854318) (lf 1098975073886666784) (lf 47830836387863)) (node (lf 135802102669479) (lf 864777995108745246) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 105561572573248) (lf 53332287348761) (lf 53332287348761)) (node (lf 958553) (lf 1071984265065775208) (lf 958553) (lf 958553))) (node (node (lf 86441664234464075638292494) (lf 8264852997332330070040) (lf 9002947946860493013028) (lf 86441664234464075638292494)) (node (lf 12953559221) (lf 918839882200645672) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 963886876812034132) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 8560036924712169029644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 7674674275065304383502) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 954848888546983964) (lf 8560262135479863541828) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 1008900882987483180) (lf 15772262603) (lf 15772262603)) (node (lf 131957033582820) (lf 1130500273559961622) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5436088335) (lf 116561319460899) (lf 882787994900365334) (lf 5436088335)) (node (lf 12148170899) (lf 963856090486456348) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 98964502806580) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856689) (lf 1130531061630828592) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782161559) (lf 107215269625920) (lf 972886377069330464) (lf 118209782161559)) (node (lf 3825655849) (lf 1008893184392675358) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905638552) (lf 1008911877969543232) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8389566525) (lf 6493893502061884063756) (lf 8389566525) (lf 8389566525))) (node (node (lf 2214830105) (lf 774702707247513624) (lf 9076626837863919976486) (lf 2214830105)) (node (lf 12953575607) (lf 1008918473160097832) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 698139315498287116) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195173) (lf 7305793435686459179020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1245318) (lf 3473751) (lf 9002947934765865107470) (lf 1245318)) (node (lf 26941189349415) (lf 7084333436405832597532) (lf 9076861048134287851600) (lf 26941189349415)) (node (lf 114912724033677) (lf 819750798149206062) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623227781164) (lf 108862053597216) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7748434236364146507923) (lf 954848888547205148) (lf 9002893895968383074326) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 86869874638878) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 864791189248278582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 891820483057057819) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330573028833030774804) (lf 131948912164931) (lf 1108015258624950304) (lf 10330573028833030774804)) (node (lf 516157) (lf 864785690750451752) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 1080980466318344264) (lf 2056415) (lf 2056415)) (node (lf 1024065) (lf 7231799293808627335180) (lf 1024065) (lf 1024065))) (node (node (lf 88255274378863047984037892) (lf 8264961083723387158552) (lf 7674674293757002055728) (lf 88255274378863047984037892)) (node (lf 869299194305118384) (lf 7084333445201925619756) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1044920335097200652) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 9002983962463372509196) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 891790796242812942) (lf 1597573)) (node (lf 8486322024707295297670) (lf 83571340066840) (lf 9076897059339120836656) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 864785691690139692) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 1130504671069667342) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 3309923) (lf 1107966880112705556) (lf 112710479093893)) (node (lf 8781505959783715651726) (lf 819740902410338332) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929432590) (lf 1080959575597367342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080995317913796782) (lf 1130517866685792292) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136316053) (lf 783720904101576748) (lf 792724797103849504) (lf 117110136316053)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 954863184882860086) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 1130522267685158992) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85835946946058649289785356) (lf 702645109585575960) (lf 7305793448880598712356) (lf 85835946946058649289785356)) (node (lf 2056363) (lf 954862082686615592) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1080976069077368908) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 7305649320498383061004) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1351813) (lf 3260743) (lf 9002749776382260445198) (lf 1351813)) (node (lf 11745468587) (lf 7822131141761518780444) (lf 8781695115361749106744) (lf 11745468587)) (node (lf 48933166964805) (lf 7896125292435443646508) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130494775867523092) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 3219847) (lf 7305793440084505690132) (lf 96217938911371)) (node (lf 106114751783085) (lf 918820091125661724) (lf 106114751783085) (lf 106114751783085)) (node (lf 16107839692) (lf 819754096684089396) (lf 16107839692) (lf 16107839692)) (node (lf 7584194609) (lf 1130533259983028262) (lf 7584194609) (lf 7584194609))) (node (node (lf 84023517438318590189256710) (lf 98964368547892) (lf 972878680487821344) (lf 84023517438318590189256710)) (node (lf 7010591510958326464662) (lf 864777998195752990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288981) (lf 918839885556187200) (lf 6510288981) (lf 6510288981)) (node (lf 7852466233) (lf 1071986464089030764) (lf 7852466233) (lf 7852466233))) (node (node (lf 855771350710796430) (lf 819738698689347608) (lf 9002983975657512042532) (lf 855771350710796430)) (node (lf 12685058205) (lf 1080969471201902632) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 116556689277012) (lf 15101321431) (lf 15101321431)) (node (lf 3391773) (lf 7305703363693911605260) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1368199) (lf 3457359) (lf 9076626824669780443150) (lf 1368199)) (node (lf 97318390243469) (lf 85770228793372) (lf 9076843027138708570180) (lf 97318390243469)) (node (lf 42336231399437) (lf 810743595270570030) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1130517865746268182) (lf 7449976939) (lf 7449976939))) (node (node (lf 5436219405) (lf 918817891968114712) (lf 1098960780235374614) (lf 5436219405)) (node (lf 1482805) (lf 1080949680932519964) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 7896161325630509187124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8892402629997261095088) (lf 1130534360165761072) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 118209782210711) (lf 5235081283) (lf 1107994367903711264) (lf 118209782210711)) (node (lf 3825639465) (lf 8265096195010743402526) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 105561572999232) (lf 761939) (lf 761939)) (node (lf 1040509) (lf 7674485122781442850828) (lf 1040509) (lf 1040509))) (node (node (lf 4362346521) (lf 7822203197156533583896) (lf 7969885243834116915238) (lf 4362346521)) (node (lf 12819292319) (lf 8456355880) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 738675560435449868) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 8707745985290935238668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597722763) (lf 3211609) (lf 9002983963562884136974) (lf 9597722763)) (node (lf 61026184060943) (lf 7895990175650529263644) (lf 9076843038133824847960) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 8265006131814288850990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 127553751547936) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46732801155093) (lf 85770363232284) (lf 9076770944255903072278) (lf 46732801155093)) (node (lf 103916265447589) (lf 7527046288075924013086) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 864791192335286326) (lf 1761367) (lf 1761367)) (node (lf 134706416615636) (lf 1044942876092203076) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12416393367) (lf 13087260750) (lf 6494001601647080685604) (lf 12416393367)) (node (lf 1007679) (lf 963864884028997672) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 117656066375752) (lf 1728667) (lf 1728667)) (node (lf 925761) (lf 738667307118886924) (lf 925761) (lf 925761))) (node (node (lf 810742502000967812) (lf 8855301930079440338968) (lf 7305793455477668479024) (lf 810742502000967812)) (node (lf 106115490054320) (lf 7895990184446622285868) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047258149) (lf 1130533258238197772) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 9003074034455920082956) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1062927584633028622) (lf 1597575)) (node (lf 31339370061863) (lf 963853891597418520) (lf 8560172056890246201400) (lf 31339370061863)) (node (lf 1026937276495052932) (lf 864785694777147436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1130517865209397262) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 3195245) (lf 7674584206371291693076) (lf 918820095354028164)) (node (lf 26941189365801) (lf 7822284264148849655836) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434573) (lf 954858786836348974) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1130537657895387172) (lf 1974385) (lf 1974385))) (node (node (lf 6641530511650192507012) (lf 94568939372588) (lf 1044926379994693664) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 810734802667208734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076770979996205891734) (lf 963870384271835190) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913337) (lf 1130537660848177232) (lf 7986913337) (lf 7986913337))) (node (node (lf 846763051944411276) (lf 8855139800492854706200) (lf 7674737337554715590692) (lf 846763051944411276)) (node (lf 4362575925) (lf 100060390408232) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 116556688949326) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 8707601870102859120652) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 7969741115451901263886) (lf 13221601413)) (node (lf 26941055131685) (lf 774704900767809564) (lf 9003083065844430651448) (lf 26941055131685)) (node (lf 57730333745223) (lf 1008900880974069804) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 936833944576983060) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95667109314694) (lf 3539325) (lf 7969885233938512265236) (lf 95667109314694)) (node (lf 105564995961004) (lf 918820094346887196) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 864790092957876276) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 1130538757541249062) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87421443301523) (lf 100063880175670) (lf 891820483057057824) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 1080950779504295966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 105561438404672) (lf 6510288921) (lf 6510288921)) (node (lf 7047159865) (lf 1130538762373087342) (lf 7047159865) (lf 7047159865))) (node (node (lf 8191210140077751713934) (lf 83571205537816) (lf 9076897052742051069988) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 5235081256) (lf 4362592287) (lf 4362592287)) (node (lf 6510321745) (lf 1080981566769725526) (lf 6510321745) (lf 6510321745)) (node (lf 3522845) (lf 9002803818478277361676) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 8560172033800502018062) (lf 13355835527)) (node (lf 130303739076749) (lf 774704902646890524) (lf 8781623065464292442182) (lf 130303739076749)) (node (lf 59928820162573) (lf 810743598894448686) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1130537656955863062) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331226124) (lf 711654507528044572) (lf 7969732112650693017622) (lf 1225023082331226124)) (node (lf 64325255864357) (lf 819741997224230942) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 963869284625989684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 1130512370469748792) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 112155421147203) (lf 1044953867785797664) (lf 1253401)) (node (lf 3825541145) (lf 963857189998084126) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 1080976068271767624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040497) (lf 8781289767206029213708) (lf 1040497) (lf 1040497))) (node (node (lf 319523) (lf 783709906502271000) (lf 8560262118987189125158) (lf 319523)) (node (lf 35737953509409) (lf 1080981565829988392) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876163) (lf 792718755963994124) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 8560181039900245147660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7453250302387237781643) (lf 3473755) (lf 9076842997451894620174) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 783712105525526556) (lf 9076870068527682142312) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 918829986596061230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 138005084799008) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 819741998096760862) (lf 747687700647411744) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 774706005782396958) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 963870381587365942) (lf 47834326425623) (lf 47834326425623)) (node (lf 134705476960436) (lf 1071964473856475204) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14563877013) (lf 116556688949315) (lf 8560036937906308562980) (lf 14563877013)) (node (lf 1548467) (lf 94566456066088) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 131949717749832) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 882782497342226444) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 83568118792216) (lf 7969885249331675054128) (lf 8412526040113556504708)) (node (lf 680003) (lf 810742495758942252) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1098955283147685900) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 675618011578810382) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1409392645) (lf 3195205) (lf 6493992582353198022670) (lf 1409392645)) (node (lf 57727649128485) (lf 1080947481775046680) (lf 7969885253729721565240) (lf 57727649128485)) (node (lf 98531217821732469624815622) (lf 954857684640268332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1062934733740933134) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3244399) (lf 7305658332095684329492) (lf 1171471)) (node (lf 4362477615) (lf 864776898818342940) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 963865986225324078) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946225) (lf 882796796832153638) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957683957892) (lf 94566322036780) (lf 936845484885409824) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 8264961087021922041886) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 1080963974583681078) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986815065) (lf 1130534362850115672) (lf 7986815065) (lf 7986815065))) (node (node (lf 8117414155484147122316) (lf 6420178589958019465240) (lf 7969930278730879074340) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 1080963973643681832) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 123153624596558) (lf 8523620447) (lf 8523620447)) (node (lf 3211543) (lf 6494001588452941152268) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3391821) (lf 7969786151448175050766) (lf 1105927)) (node (lf 59926672416781) (lf 864776894657396764) (lf 8560181070686570725444) (lf 59926672416781)) (node (lf 57730333810761) (lf 8265105209906579554348) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129453998121) (lf 1130531059751780372) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2214715405) (lf 3441023) (lf 9076770943156391444500) (lf 2214715405)) (node (lf 131954281685164) (lf 85770363322396) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 963869282075738164) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074449) (lf 1130512369932877872) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 100615985504407) (lf 105558351306816) (lf 1071964470836232224) (lf 100615985504407)) (node (lf 31339772813337) (lf 8265060166213724373022) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764505) (lf 954868682440998976) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007723) (lf 5460875833932270125068) (lf 1007723) (lf 1007723))) (node (node (lf 2214846489) (lf 7822194189957278826520) (lf 8560081975002093977638) (lf 2214846489)) (node (lf 8523341879) (lf 131948912115752) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179345) (lf 123153759043680) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473695) (lf 7674674273965792755724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10201645188) (lf 3539285) (lf 9002902898769591320590) (lf 10201645188)) (node (lf 8707709976289488486540) (lf 774704906136551452) (lf 9076843028238220197958) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 819750794927980590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 138000520839200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 85766739353628) (lf 9076545764274534137878) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 963857187447570462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 1080962874937835572) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 1130533261190987832) (lf 16577880243) (lf 16577880243))) (node (node (lf 48930482233365) (lf 112158508154947) (lf 1108004263508508704) (lf 48930482233365)) (node (lf 106115288703129) (lf 1080950780309930014) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 131948912164936) (lf 2056413) (lf 2056413)) (node (lf 8523751489) (lf 6493920523659648335884) (lf 8523751489) (lf 8523751489))) (node (node (lf 1466531) (lf 810731504266543128) (lf 9076861025044543668262) (lf 1466531)) (node (lf 96716463925156082222497824) (lf 123153758814248) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1892515) (lf 891797947766325260) (lf 1892515) (lf 1892515)) (node (lf 3424553) (lf 9002947933666353479692) (lf 3424553) (lf 3424553)))) (node (node (node (lf 42334217674763) (lf 3375457) (lf 9076897040647423164430) (lf 42334217674763)) (node (lf 131403519221927) (lf 8264952078723155656732) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028331806735) (lf 1080959575597318190) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 138005219033120) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235091) (lf 86866653634590) (lf 891802890870751264) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 7527055295275178770462) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 7896125297933001785398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800631) (lf 1130517868967493702) (lf 8523800631) (lf 8523800631))) (node (node (lf 237595) (lf 123153624596547) (lf 7969786163542802956324) (lf 237595)) (node (lf 1564851) (lf 918829986595848232) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 1008918473160114252) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 1044912086343483404) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 918817892102406168) (lf 9076689893756261417008) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 85221680873486) (lf 16443580645) (lf 16443580645)) (node (lf 3522869) (lf 7305586271203111387150) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p27909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ec034425389de1c22126c253049a0e4a9cad2e710554e4e40b8832a72305d4034538f8e4a469a9c6d10103464e24034538b8e3246a23ebc87d0fad4e260ab817b02ea467c84b84f301be04ba354c4310d52190a9c3c5e10d191c3e315870f270b178434a451984da07fa28bc5170ac614629c1c05d25ed4e06264840aa6ff0fc4023843109fa4de6994937902654df630584db2669222e1fc888aa6f70c549b9412f87e6107c0979379a6e220ba994c61d09fa107a214c17126510cde318805108510cd619a837f066d4dde015870ca6eb17fc324537383ae185c022820088470fec211537191421e82184c057084d0c16184837706094b9602e92e48ed704242ca84e68ec34dc43b5876117c54dc65ee875517bd0556015805f002202620a8c1550026054237bc1d9006a07ba379c0e3022d19e637b85d50de519d633c85d30ce94dbe45a87e9914e1fa29b6c6e90dd634fa9b5c22d04f14da630781f6a6cf01bc04a53658db21bc29b1c6d90c161bc2107c3cf07a2083a9b0c3cd065d412e9b0904920961cac8265361a6c21cdc396906ea6c341ac3979074a6bf4124398904aa6bb1ccc835535b907e22c4425503d87960fa20f3c1d5004209040f34fb181c604727a3cf471f623d3c065903ca6b301bc05b535780de02ca386c06f01311c2638485dd0e194c761e583ea93e74c740e38997037626a24cacd49130f1d3c6a348c593e21d3c4f945cd930e26522e5c5cd0ab2172a40ac8c506e6206c40a5355917e20164558804932b4c6c4ca81bb134d4c6e0df81c71461268698d935503a607144d05355a636269c0e189eca63706fc0e881cf165506760c1819c931b4c6c0e981d1039a26329a9c5b10b893ec606280bf1f614d460378096a69f01bc05a4f47818e03340688f46a69b0c44100534b87920f929a4c0150bc94d1e310934587e61072916d3450e5a1cac9165345a4761cdc939534387e6012420f5341858a0e4a99fc17126311c5e38b871524514cf60ed862f0bc94cee32181ff26731a4c44853379dc60b54720485b9156216a99ac3f90062105a999c5e50e821b742ba533187e21022997c8ad10514cb6996932f222e0844882532f843e086487b532da1f2448c10a910ea65707540f35329809a0182993c6230c891b6e3a086da9ef70fc42f6843b08111b6e36d8574813b027406780c1202102767a080c91ef5026e04d800901394c9625181c501b14a8e1e792a2a64706041de812503514c860c083c1015a06aa0d9c18503654c7e3c087bca63b265c0df8a329b7b1d8c3a78dbc930f07440e681c5130d286650c8a1b0ea2287298dd31b132a072c4f6531b838e073c54c412185661b3208dc11b001604821f7c1d9005e183417b81f487db0fbc1ba83ec80d301a40038066a633013403353178076104a3bcc0050ef21dda32bc65708954b0615792c08f4f22ac3d353158c021042989c5ef03cd1f3e1fd87ce8f371f34079877b8ef61e6a988c6cb0c954c3e0ed862904150cb6196850aa61b18c436c83290e154c2e1658392a3bb0fec3138428a3af4c2c8eb872323b94c2e39b872123b541de1628330a09f4c2c83b90710e6e413a985d30b20d61c84824530b8e461c7c825530987f61092983c3f903b200f400d489d915a2272712ce271c4a15d2982c60f007a1052981c87d10491f1e45787c68a171b6438544258a161092980c62725f91f3e28584288eff1dfc3e74077831201da97fc3fb08494bf61fd8426a5f718d414552f787f64bda3dcc5a10b5630da089c1130f714be6244929f8f061efa427d29f109d4bde31a8426a5eb076c10752898b224a22979c3b10335044e45d887e8207044c081801aa5e303fc086801aa5df08bc147419b8b2a066a215c3fb08554bb631a842aa5c7060c97152e183064b82424c8bb10914bae411879991421e6244cc8a911314ba636c86ee8fff163c23847878f0e1ffa973c8af103d4b9631a820c90d32264454882090c322ec43047838f06213a3f2c8b10fc91e063c08864901321a44438808a5c7165c970c3ab03394b7e412887d0f994b761d492b890df207c457886ea517165c94552db8ff622ac3d852d9903e22bc44952d7830a062405a46718ca619c296ac7fb115622ca969c22f05154b462e88706a59f4b3c395872d225d4b3e898872f22ad193689891570e464592325c64b0ba21932966d13322ba1cdc8b152cb8bba178434552c98ba2174c34552c78c561c1a962c1bb16694b0e0dd8b3aa5830ea41f252bf86be4a3295ec38705254aee047819ca57308bc12f52b786f20a2a95ac04b00c6002405a47af8f061e3c06c479191621eba3c2c7850f2106d605881b48ff322c43fc52b385860b82958c6d90de54abe29084b509a54ab66b080a316714aae16292a9845e0eb41c952a782fe162c0c852a5875e041c93f52a3830a04fc0d952a18bfe1912445c60b082d1a4e45687d08d231a442ed86928177028480440b98172004405d47f58f0e1fd23bac7751116173a94fc8a711814a7613c929b91821fc645387f08fdb22ec3f6529981c6006a94bc18503694a5602580b4a5272064948c8bb0f714a3e46187c1910e1f0245cc8bb11714a361d383e4a517060c049928987620672943c7850f694a160bf808103264a0e06c92818f5e22c43c5419b830604240cd527f8306066a223c44708dd) (q (ReplayFast.packedGroup 6 0x10c49cc919080d74f348cf820d22ea425c03391970fa243549c7817b00ce18549be9191004e029c10c917d00d60c5435491a880d74df48c8802701be05ec0eb80670c2a0fcc9bf91a904a60c84191807d04061f4c3ec87d5115e205c450877710661e84002841d025a01ac0d080a9252a409a03ec17b03ae099403e91a504e6409c055c04b27ad01f6033937d2322037c9bf91a9004e17b40bd861507e63a3c746862b00fa0d941f183930cb202ac9a2882b115e207c20486f5105218148d1407d80ce037c9bf91a90c56009c2f6861507e63a3c74682cf05e60e4c32c80ab268a20ac457881f0eee1e5c204800501e6113403e824c8157099403385ed0d1e1af48d188290812207445687730f3a00149ce80ab064920a67478e8d089a116c126c24d1f21094e03386152202094c4ec40a7a6fa464401380df02f6019c30a93b72352029c354d10113b20c2c12940a7a76e46a40bd806726fa46442f6861507e64dcc4d780a70fa6190c35488af2346207c30286f506b21dbc4d846a383ae1a8a3e8d19f0653019c194817b00ce4f3c35a432986524e2a35ac04d27b51a8e13686a32675101e99c864286c71ad432140a783ae019c30a83f31126224445788ad0eee1e743e88829000a04b4101841d014e09949ce83258096409a175c031085108369e68067009e4e948d493d3279a013c8cb806702f60834218806500624642106d3cd02f6013c9d291a903b6425c03391970c2a3a3c7468713234e4df48c8820d21aa037c27e812f26fe0c2c104836106c60e9c17583c9072644041418406841b019c02793a523521c4c8d3817b03b6465c7478e8d064a0824106836106c618bc1d382eb079246941c98283204e121450786ff13c94f6e0a9800b00bd4f6639b919ea7af017c9eac009016d09361268154a7a71c7c8cf53a583b64e9242cc8b110b14e061f885ed27014f469d9919ea75f0fcc9d75387a70e1c12205c3f108154bb61fd805d25d908060eb8200a783075c30b93c0a79f14349c553cd80ce1ccc8c453b38e62019a972c1db25c94ebe279841e8a33075c28c53ab89fe21962ab8865115621d2972c32525c9184e2f686130d46190a9d2c63327554e8639091a8a73f1ccc03353938e32019a9c4c6ff13f913b60ba84ec8f9f016c3e751a18b26139a033c06723424d36313842787f6014421348a58d82191a033d34d007e465c1f991a1009a013c02590d522ea409c0eb862100ce188c31291a5235209cc24284fd062a4e4a033c067234222948cb93af232210bc9cb919e914b4d3402690d5009e45d48c4830f114a4e248be48a5a32e4d3402791750c42075c0259027007e468432586970d821b1c8d291a304e6193c10188a50d0d4e269a6804b2711225e4578896a727080c3eb8420a69b465c033934d272e467c2179191271b00c4031489f9152227a9bcc23f0be6116c9de534da31246849a6862526f122963ec88171149202e300880aa713409c0629100a6f34dd49d0534da76646a2405c4dd273d1e8e45d880b06e5019e033805100ce00fc8d091970f460134027804b21aa45d4813862127192e9606f815d0992009c07b49d987e6107c41788a10f4220ac457879701be04bc09981bb061603cc167836093671b6438247a3a32e01a4027804d0096409c01f91890c964e940ab917523124354187817722022e9484b81a30d82037c09691a50f464e4c412c619090a4d12070c30f2745019e8d0930100cd01ee0bb84ec80cf019c03191a100f605bc0bd8157006203848c8407b80ce465c03d90d502e24d3203dc063005a425c06f802b1f2200c48c8801d008e0fcc32591010d2e032c05f917d204e1b1c36093bb234646948ba845b0be6193c0eb8409104a207443e88ad11361dcc332807b000921b60ed92e48ffb05a403244ed805a017a274c4e90ab613b230fc0490c3d101e0d1902685c716c42e440f5a12e056488040e1a33e465c1f990d5008e13cc07081d70c42107c41588af103e1ddc3cb82e300be0074016802b212e3e4406f84c9000a03d403e840685c713cc1f98047083e20a4456886d105622bc3cb81752712425c88080df004e132407a81bd0a7503868cb919f21aa13cc02391a107e645d407081db0c5208340ba830b064e425c8d480df26f1089e01180df0992063407a40e1a32e467c86a84f3008e468419d83f322ea076c314820d06160c9c8d48517265226cc41782270e2a22843f091a70f42229c09987fd01c2037c171909705f2276220bc3f9082d4f2e2ca81988ba7174c3474ba5a20245d48c4917d042e0f5c5cb93c717494f260158062a78f0f1c197837707c94f1631493aea78722b43ce53c1861e0802236c3f9006e11b2343c4850d0d0bc6312864885d30bc41748392a77f18a4324461f8c3a1f5c0eb861ea77b193c33247cf8c4e1f3a9ddc27d261d4ee613280b6a76f0fcc18a932927461f5e3eb883088db11b420a53b58bfe4ba29d9c71d231115962b285c8a763076c10653af8c0219229a6d3a52311187e30f934ca75b09b434353ab864e08329cfc3f9273d1bd636c86f4a7531b0432553a78f221eea9d2c735233d4e7e01d84168deb1bd426284db273d4e8e0eb862104014e8639491a6a73f102c8c8539d825a00140d0806b015202f4813539b84ca02f230ec3f30c3a13c420f5399a6fa469c3969189272f) (ReplayFast.packedGroup 6 0x45be142862f25e921f6142887ca1af435c279916ea1ab435445d44c189821b7c073412d81be056c0965175808e4eba196c633065944261ae83e4a2031fa43e850c58c66082a84bc3a7060140c6073801aa0474e543ce501da322434a456c62b11593fe62cb919c9ef7114c7bd4ff584ca0ae218fc31f02a5029e02280a69f23163427248af808222ba6aed0270d6e425a4f2c58f08dd101622684049177008c4f248a18bee102a43dc26b03fd20be1ba8338826704cc03447d78062180420a41339aba1f5c8be9101117645d40159081200e3fe4033901d10f6019c0ab902502ee3fd40bd90211f2240ac09993a9114104ce810830f1fea037c81280470cae20bc9b8813309fa40c43129375060a40bc16c8cba9f231884023821b014e1cb474687d30d2640bc973889126fa408c0138f91092e3dea3ebcd5d22fa22ec8ba802b22021f5c0bd80672102462c23e8043218a031c87d90f7061e1ed43108e8d1066085c07990f9040609cc9d491088faf00ac840806702f6462c033847d218a031c87d910521ee0c3c10d87d6a18b4314033519d875649fa8c5c0c721fd40a61e581ae9abb45f46ae902522023fe481484f31176019c80385bb0b9635b28b7c4fd2361435e86b84f121b135768be88bb2202019c86280c72206357487f4e8d861e1f5a45dc067117645f47464e8f89d61512746d16f018e43f421690fe917745d4015806711763a3474790250c0210cc20b90290a8605dc0bd937d1fea4084817830505b24674450918aa33b401c300887310f53a3602891dd1d1945c6645812b18bd4206027806293b318944d948bba2fa27640bb88ba93b345f48ba802b00ce45c40bd937d060a276430084170a86031c87f908121f6442c23e82d92317129466650c5818e43124ecc06722fa27640638066a2f70b240735171a2fa22ee03380c71175221e443918b22e208648bd5197899a354a6aec47d09e635728c8c4f309ea46728c4c5b103611386270888aa2fb014497f517780a24772746d02b1d1a05ec9be90210e5a40ba224c44900ed45d64528066a2df40942169022a203019c458802b114b229480380c31edd435696c8f90a12f4ce47c8502d8c2a4d12813c04104d6185c0ff4f918bda190a747d02b086a4092746d029087e40aa3ebc6570f2f1f5c3cb49e588aa3dea446c88d0cad2766882843521fd22ee881843321fd22c60268062915f1ed4310826b111922b6965870491574b2499348a98b624a5a453c5910331229606380cd1e85228623e847b2059223e2c785c8911b20cc07981fe910f221c8c0821722ed221e10d822322dd221613f887d8c5e082a43dc0c701a2407a097c047025d21e61d092848653185c19446878c564e1a113c6190d0d057e0af822690ef4b3c966432587f20c9243ac02b00bd21ce31188a48d3f1a7c9bc487187e64ca2070c04901c11c5e389871690ab0754989485183a24c6a0c8c17f032106960c081a4835706040d5481b8b2e4aea3a4c7390e9107960ea81e483d307540f4419382fe064a0cac17f0329063e0bf818e880b0fc4202440d87e210320d6c181035906a60c081a8834f06040d3420383ae080a20fc3f3083d07fe0eb81fe836b0f440da474d8e761d32210c3f308410f8e21e83e28f87206c3e147b790361eda3d5c81b0f551e4e40d8792901b221c4064845910e2212421c88710a1205e44388448efb205c3be483190fa20c241fc8a7108520ee453883a8fc3229c3f0478f914e1e3a41cc8ab10711fee45587fa8fbf22ac3ef47d991621f623b9c8b10ee520a6458883e901f22ec407480191762002412c8a910a9001645680048b9f223c2e7481f911a173a2abc87b0aad204e43a8556902321dc2ab480f90e2155a406c8790aad1f66439855686e7203c1b947d190220dca3b9c80d06e500163b980048efb1df400247b58c42012423e93448f43060c9e5479d808620923cbc04927450cde1fd833686130fec184420f83b6083a3bbc1d926d1079e2fa81e68caf01249a343fd87fa195a37ac5ab26411af61fc93168d530f2496046a380b64c22261c3f9262911b60c1928881cf061c073420b83b6082a225c3fd0895065e0c181968333060c0cc419f8306067a0fbc1d903ed07d60ec81f483e307640f841f383b207ca104c1db0411104e1fc8412859b077c16643ff87fe130a0f7c1d903dd06c60c281b0836f06140db41af830a06ba20ac3f9082910461fc8410884b01549dd441d87f24c12192c467082901ae1c383810661019e033919700d601241929174881304dc00d4067881201341fd8067084a467a131c16f2631019e20480670e6e1c7c39591892352469c287930c84bb09741bc826288131074204804f21aa011c97b9196883b102402792f700d51026204939727a10bce2ab837305e621e2204c06723124f6486a91752312019c022806b01524e821f1c02727010d9608b801901290ca610c86a2849b014407ac62d25f902a61fd8509066d01ae033824d273e4624194806b21aa03d49d980a9233d0c96033939f231208349c543238c0e11b2190c3cd25550be63da837305e7221c4094253859e0472035c06700d60936398919e841b013c9d2406b80d602a6033939f23124e4c8d480a9271d03ce40b87d88153137c17c92b0814f086c9e0407d8ab61442035c0670e62465c033919f00d6))) (q (q (ReplayFast.packedGroup 6 0x1bfc09586eb21e927d62d785410b8d278e222848c8c7b263c31e8591075249fc0cd83eb07da0f240bc85c70b5e1d3c05c8c811ad22f046b792ad053a148481f463d8b220ea493f81072516066c15a89e302f2192c9e787510c79278e25785ca8c7b19e46628d6917820d3c375863d2461272637386e91979263e0df898f13f21d5c4fe498f875206fc15a89fd078a16b40dd898f251627d41f589f707920f1c0518445093227244f18685091a1e0c46093890e994a7e94f848ca7c316c495153df858607ec3e882778fe209da40ac73b0e060b0c40a48538c561c1227cc0ad0b561cec342848d1096214c3c187d90f8623040d684f90e994f7637f874ca7b716ac095841b25f206b2427c84f090d4f660758190a7a70e0412d484f909e1d329e8c11524fd4f3e3a78d76901b203446153cd90b6133a40ac8150e994f2e1e483eaa78714a492d53c18e9e36429ddc59123394ee627293b78ac6171a9d9c12906354ebe16187a2a72b16bc9ca53a9a59e11729d1d39308bd4e861cd8581010e4e7e0788194a73b16342e35399a72606529cac53d0b8d1fd63fa8852a72720fc3d9538f8c62109a9c5c60d03e14e1e3a78b60a70322d441f8460a6ff44ec0c690b0a51b0f1c1ac928ca6f32efc1a78cc2a6e700e40f753698f0612229a3c60303e14cee2c892e0a67316440ce405b80b64bfa994c3c706ba0fa2992c08501420a640d59325264f1e3c3df53218bf6008298dc60324cd4c6610e8020a533014c94c53178c4207fa8b7c05522dd4c5613c87f10fa1191e31186bf2592191a989c05701e9228626688a0a61b1e0c408487d80aa21f2984c03503e507a630781e890130c6c4048502a59b00e496642538bf6094a982c5b3252d0bf601c860d05fa07d297ec86309fd00de01b8412a5ef17bc01041e9807a105a03fc07f03d14bd62fd93312656113411a870c89c31804192403b80761382192c03706494bae2c084b525b31184967c83f1021146630d8518a59b180c960c2f503e94a1616b9284a57717ec99852898c4e0c22942c5f903d103de162833280ff01fc07b527d866a0c3c5cb527b8c06192293ac6270c9149c631a820a86c722441b15267805e07ca930c62324a31afc3225235809601bc8cf4021804208ec995520b804e0b540f451df805e10a28c8d1910f8946d6022830f0401468e269885b1025459e30681f4a1e70b141e68332a187156428a50798ba24bf27f8c3ad25711e7e017804f0f3d33d630181f298b71f1c4498642904f00a42fd8b1b05aa1dfe413877f03d12c6e264840a800b001458d9078800b00148d38ff0800b001490580cb22cd2c6e002920b018a459a3cfc6290c064ec410581f5064207ca3bdc60f03e903e61c0825e800b03e47f88005234641e207cc0f923be1de602793c882bf183c0f9415d849e07ca07cc0f9009a0014944907881f31e7c93a90f30ef6057c861877924e2057406f80f9000a41e431084f3025e068c8b347cb809a05bc02f479f8ef24aea3cdc02f03dd1de607c81f9000a41e49cb923500d205c48b390f3066a068c1878b1b035e0f4467a80a518b503e60348779236a03e492885fb0f964e5c91a821302be430c01382d503d21f149e1800520f201040b8916721e6068c187812c8ef3057c86180f924a2009c1f887cb272e48d400290790082075c017806308520144879916724c2037c18781a3086204b493a879f0c061de40f9806d049e3fc207cc79b24ce001483c80f9236a1074233927a81f3057c861879b24ce1f2c9cb923526fa49f401880250bf2084c94292750c0203e41928ff08f9749c43e59275086e10f49309251256301449c647cba4e2001483c87cb24a210bc93080512513018c015927b9fe2468e05f91668f971e6c93386cb000a41e402081d702be430c0188601271a0c94439864700a201347f8927b0c224984879806d003e0fcc24280df09e61df63be883308411e6e00291a320f1057e0af92710f2b05dc034415f805a057c879804d0ff9057e8b381230a3a00b400290790346057c933879524c2145c279873124ea1b2c840806923be05d491a8335061e2c748c484b28f2b00b402880628ef74d34930415f800a031c83c400580961dec002804b00d2018c00e802f005a00ac8da90c31fe217ec3ca815f246a08841099275084a477a0afc17b04c649c487991670992057c975840a8f2b012c0028063005e46d4034879524ea10948ef8213246a05ec938842f260249823cac221087a48d40bd9270800b012c002877ba71a4942002c00523ba0074017802d005646d48618ff10bf603e6034939702ae05c491a916721e60b540c680df0f3607a203fc7990f95001602592712562430c95d9275084a477c9c69251004e13248ee802f005646d47f885fb00d2055c002923505aa07a43e58799251203e2002c5fb0992009c1f881d704c643cc8b380df008a057c3ca877b0f3200143e68823265601fc20652bb8e6249c2958c04b255700b4031529586760cd41878b9aa51306348b35285a6fa1cb493e51dd8096018a8d4c107075e165c93f51a780964f228d2c0290bde190c44992e70f8e4cc4995844d046a4dda129c029081607a42628252a347031c8b34d5d8c2e357223cc803063511ce239855d08f12236310804904da11ec446519f8c4201248c8c693277207fa8c5c66d0d9d) (ReplayFast.packedGroup 6 0x199c3b2891a91b70dec1c6825f0d5e061c0c48ded1d5a236c00d81d91d2208ec108890691b70dec1c6825f0d5e3ab46f68189030a0fe41fd8ef31e0a008c310804912223a4411d85fb04224cac46d87c49223175c0f948db8d2621ec0ff939b1c3d1abe2b981870ac206240ed801b07f2175c23b86af1bda236c0f98e9091b7060c11d93788d5f15842b983f908ee0fec488823d0bea245446d8ddb1bbe00a43578de70d5a1854218821f18b62152357c5610ae60fe423b823d122a236c6ed84530d5e378a46dc183047a236a357c6bf0d5e2472488c5d70306244411f9379922a236e04188da922307cc6e7490f830e0624488890f003529a611e8dce834f049c0d341d383a629a20f8c2f703e14b0e0438192a53b07740ed8288a1b315fc9ec4d67854603720a7c3cf0b66053c0d94cc38afe073453c4be9879e04fc0d74bb78b6605040d84aa98dfa106c27f8aa789122a163c18866911316cc0a081b284971e4c444424784960dac1234a79874202040c94a69839a071451446558caa112a148c5872702502a146c29107020a323d0c1090f4120261d79420872b0e544048d24948312d440749f78b221722404c1c327fd1fde3b38d7a8c7b164495242798d0a09e21cad3ff0c7a4faca1994370fee0e541d583a714d227dc19d835d2862290453c88090dd2172c25581bb14ae2a1455081e305864b54a05480994f20cec0dd880895471ba43758d6893ef4ffc9f594330fee0eac534943707da29041d38a7917d20acc1a78aa30a86330c4fb4a418376290253cc1bb14f12a8e3fb83a70cf24ffc1d5943314d20fb4a1889c917d20acc55180b9015a4132534c3ab1acd1fde9ff81bb27d62edc1af87f70c7a4ffca19943714ae2aa4520940d07da4ca4a168a69052a2a141d9822d03f627dc05082750b5a1fcc3e081ad02562a9c2a0942f0d0a2a8a5dbc7f728664ffc5db8d6783762aa25dbc7f70c7a4ffc9f58181281a4ca44fb873b078a2edc55186850376295c5208a79150a08b414c839b27bd330e9ff85cb0d861b2c55180b9015a1a14836873120e520264048a8497d30acc5dbc1bb14d127de9618aac91731a1494e874c8fef18f49ff93eb286650dc0cd8591267649fc08393790fee05ac0bc835d01d201e42e385cb0b5e27dc45c8d7893ef03a403c93cf117312ac86c47f7a7d618f49ff9433286e164493f937902f20d7419d810701d2066c0c581810fee50341f585c70b960ecc2d78491095622e4a148b7d176a2f0c5dd8bb70b024f8a45cc63d27fe4faca1994370336164493f80e9020e4de419d835d0fee50340bc85cb020a4cec2558099002208242e385af0e1205ac0c588b919fa35c40958be8917318f49ff93eb286650dc0cd859124fe041c9bc835d02f2171c2d7870902d627da3fbc181184a2efc6b38d79198633e439d83c50b5a0e6c37594230dfe0b0c3fb87fb06e622e4400822b045a1d3418c8c7f0cf607e41e4828aa6f3164493f8107020a07bc0cd9441184a2efc9bc8d6719861bac0f18679231951062c8927f28825116255944382ee172aa20c59124fe041499d8099287f0044031543d85860d0405093f4a1b31c2414a89f7198e2f0c6ad8cfd1af630a432f90d8a8771f8c3f68274a8135024121543986ba0fb2a1bd4351ae61d3c6ba54358eb21d946bd44bf897e039aa19c757283d50c60dd8aaaa58b0eac9944aa3a58a2a8aa17c5af0b5a0f1413c87f30fe21f0446081ad0e9a048c37c85c70ab61452947c5ad078a1c0c947542d874e0d7c1f4542b80aa0822a14ca4103362ee2a13c5430b9550963fd82dea8470e6c0f1834f05c950860838196916f18240f947f584f21fd424646dd87424e8437687b7116e502a1ffc6dd07fd507e3b18d7a846f08dc16e541d874e0fa2947c12b0e9a4a3c0d653eba7d6506e4fe94178e9e27ea9f5c1bf27fd09163d187e30489437ea0b8278a1b7016410450d987360b0c19e81e305ba50241254c7d8c1207c23e8c1fb077a06041b987d1100a1fc49f54be998fa30a45f48c2103f61c0c86f4c7da1b607ec5348c83189e31f499d81e30e061bdc86c50dba1be436c14b8c830e0631f2a0cc77310060c5aa0bc7c10fe550560fd8274a8270e9c99452d5a5aa0b7a9ffd3ff16714e562c69394a8230dc416f540f85860d0416f540d87920acc1f5540189225002a05c65f0b0e1d22a04c7fb0fcd501e1b682e0a80b11142305403896a148428154018b5e17229b0c20526c119a633586690bc944261e391088c7b18f459c863d27ff1d3c59d53fd856a0fb29fdc2c506054fe607482e490130b0c4044aa58c0e105a3c3c78710bd18f60e1863c90130ef428e85410a862a9c55285a702561c0425a8808a7ef1644236927f0066022407d801a8c7b18f469253f5877a169c0958701035a0c6c9f9c8050f794fc62a085caa7df182c20a4d259a4e1d3c69244bb8976039a9f6c7b710bd4fae18b81a304e94fa63b18d78931f18240fa463d931e18f49f493e507524b0c6418aad0142066c2c8927f020e331c6b58d7b0dda4f9464186790ec635e415a80b917860a7482053e9838a35d29f3c10706054f961d482af27954ab625b85128c7b18f495653e3888a13e29c4c1fb06314ab60e2874f1ae533de074927e8c7b18f40dd874f155527de33c874f13ed32f637f8cf693ef33ec6628d6f1ad2)) (q (ReplayFast.packedGroup 6 0x4f42196c50d0659371e10c902690e3011c4384dc3879622a2616d22d0e261c8438f922a9037060c40d41b5830a06d25fdc3ab033507de30481f682bf00f40af4777807a1dda5fcc3cb11112de6a08824296d716249614b698b62150c2e34103a4fe0674037810295d3160c07683a50321170e2c784ab0b85095e2c48256954f0ec49fb4a6983564c9c06d4a598b4e049c0d4492b85664adc1f34927827e0f3c1974923a52e0e5239fc58b0325095e041819283ef00d412b81f68e7b1cf439f87749243168c25a8aa70a01094e97387c704a5244601485fb0815062602680e302d2054a0c3c1870312244248ec47b0cad101e20381fe9237068c56a477f8bf600a445082db0efd246601485fb2655245e02a934e922b005c9a449138bf6482a488c1d9006a006a483c035120d17e601e85f8921f051c0be49078c12095c0f948f384e612148b88b0091e3133464448e3805e17e245bc6c70c9517e612888b680ff17e416d807e8d5f1b2c257468f8426191e1878ad68c0f182c32345d985ea139a2b9c5ad0355017602e92708ad34e9428a4389865e085c1878b78860f0e24183438d963a02846304389817a0e246eb80bf0096382a1c4c0cb018a012c6e14307817a39746e580c1009637fa05ec3070d1e03d405e437b805217ec471932081eb181c01885d8817b15a4031802f071202f40658dce817b018c1bd838d005e096447983890d5e00b42b480bd0476371a05ec38911e60dec1c68063005e09644788569030606142b98ddb072a10c46ef80f5017a03146e146af8306061456981bb146d15ce11d86ae871323cc1bd838d00c600bc12c85730ad2241c6e58e6304762da41c480f5017a03046ff4907805e3962479c063005e23c42b4821f1b9e3964065856891e315cc6f3856925ae030470d45738d1e15cc18348e3a5be4cc246dc6450bde316a3e4c08316d51a3e3e4856925ae1a3c0648dc28d1f1a3c3e4cde30ad2032c73546af831a28da347c0cf0ad1199e3a78c268ca7188c34540bd871a0e0c0c48185017a4bec184464789b61042194c0490651191610f92f68bc7194c99e45699bae397496b85688bb3119420a45d78e96356a2b9c6c50c9515a605f8e0a8ac317f43628644860f15a4183856100623aea2b0c3071bae3b242b48561048200bc74345618ac215cc2008477060e375c764845b0ad20dec1c6825f030629640168e31031a3972183c3071bda030496b8e1e8adf1afc257430786f60e3412f85690bae176401883070196398a183c5610ae600c423b802d047e116c183856f019e38da2b7c45b0ac215cc23b80f5183638d421886471c790c1e0c18a59031a03d460d83070713399c2188e6e860f00c4017802d060e188c9ba4307830629641bd8561071215bc18384eb17f203c461645d9803a00c4017802d1bb61abc6e785e31bce188c9ba8dc71b9e376c1bd8561071215bc6fa830709d617622f1c5f30d5a087c42a87c7112603d46ef84310c2a190a2efc89b26064cc22ecc4cd05b62fea2ebc38d0706175c96b828e8baf0dec1c6825f0ad217642ef86af0bae060c0c285e31b8609bc5298ae90376372a2ebc5610ae615a4018847706f60e3412f85d90bbe1abc0c481850bae199c0f387c911321a7c06080b31c21199e0188189030a3a2c22d8beb04de02cc70145d78062199c2eb8e8a8ccf00c410f82110cce116c777930f1d3d199e14e8bea8bbf1abc2b985611be23a4c01884771dee116c5b5821f04223ac49878f268bb300bc2b445d788b62fac61a8685185515a61bd838d04be175c2ec837b071a097c0c383830312177c33386af0ad20a2c0ed801b12461d3c49045698d5e06240c2890f0ad23cbc13780b31c3d15a64878189030a02f40c381890ad2076c00d83f90d1d1abe3578a691bd9199e2ef85d906f60e3412f8573030e0e0c2b0818908ee0fe400d81db0516178c2b4890f0d5e199c6f646af847608fc74845698ad209bc1358eb08ad315cc2b485610ade381c1368e248bc706240c280bc8bbf17641bd838d04be15cc0c383830ac206240c28ec91bae3b3474388db048211dc1fc801b03b60a2c74c890f04e602f470545d986f60e3412f8573030e15840c485e31d92375c3578e870482236c23a847707f2006c0ed8e990bbe1764483821524a23b1246dce870482061c0c488f108b63aec1fc801b0bb21052357cdd71d920dec1c6825f0ae6061c0c1856103120764983801b08ee3aec22d89150102238a333cdd31b86373c135823d121d175e0c381890bad178e46d837b071a097c35781870312178c11e823f1b9e076400d823f0312061c11e8dcf260e15842b984771ba60e341c192d70512370c333826b0cbe249a333cdd3071a0e0c1448dc304d624aa2ebc1f303b2175c00d45e386f60e3412f86af11b6178c2b0857308ee4b5c33348f1830e062448989150035199e1c68187070606240c28289121e1a3c00d891711e2199c489468f830a246448a88f30ccf02b4708845b1b85178e1bd838d04be06240c383f90036176446d86af0ae60e0c2b0841508ea1a3c48885e31ba64b5c94e86671b8524462ef85d9043e08449288ea88d1f06240c393071d064b5c0c4818707f2006c9838383253a380c333c26b121d178e0c4818707f2006c2ec8415089a178c2ef83830bea079c3e4889925ae4a7434786970956) (ReplayFast.packedGroup 6 0x261a4e8c3c3014a1a142d48499088a1fd24e0c2c51c3d22e69ed8d46848f31bc1d7903d048e27021a2c5a91171091e63783af07d23a2c0508c6f075e40f49619321045a0d146838e6b13a20dfc1e383011c624de40f087bb0f7e1ef41d187e50fe2201412382432702282603c92e2848f021432f824693a328244e84e6b85323a2a6f1c8c30e99341e6f1837f28590d1663783af207a0d144e0d3e316b50d169908e8b1cd631bc4e083af207a45c4050822d258638c4a0587bf0f7a1fc440283451a3609e46835381978e0d146804e319d3238c468d4345824a07ec1a293809cd73a2c7359450938339aca2f83af207a270414c9462a7c71d3c5ae532781424c9a9bccb5b26f24b7c9f154639cd62704504ca1d134e08b40508a090d0a3bbaa30c22d26dd4aee95d8a1aa8bf0ebc0838809285a0dfc17f860d26114c9e99380d2823300b408c545b81363e02124d11f0491059e1ab8166a85f08b412153d1879650b2745d42f194131be7458c6f15321d6c566520b800e4d9a637ce8b1cd6516c63793d11c3602049058e0b28bb1d6c6a3520b8532482a9e8ce8b18de02946998da10eaa367a637d3d118dd516e6098c450eaa311a13cc3c3014a09e2a2cc3cb252d50761ab8164a6df0e8c6e7936f1c0d4aee3a78a1c9d173a2c95bc3cb28393a2e7458acb0e9e2b32745d2b725864c840408e6b05324aec74580d2a56f0e9c73592b707d14e6e1dd83c31a35140e38084b50a4204ac28153219cd631143a78c46a56f0f1c95b51bf844246fa94dd29b06654b0e1e083c316b94ade6508c63160e4adc64683bd26414aee3c4929125764e6c6df52bb8f161e443c4929125763a6496154578ada157c27254558f660204a29c22d0fd2090aa05d40b17b9514614c829d16e1513e42c84d281b3029406c40978056025a888c2152221508e025804f05114fae0a1936085db0e1c176825aa1ab43545d6835713d92e165c28bad053a31ba953c3ad03d6504281cc62f0d1939ae97d93eb1cd60f2481c4e9f874a095a749c3a5254d39ae97d903927d639ac1e383cb28460f84a05942f053a3a7ca158e929d3f39aca1193eb078e502c1f0944f1d3e50baa27c74f1a35508e1f694231cd551362af8e02a8971bf4688540b8e9e2f7a9f5d40b27d550be3a78ca2a81750bca0540538366014c94b544980be21d4016819684f70f0c13d544783f60d1c8dc5441870e0962a18c8990cc950be735942328531d3c70d5423856a36f23d4c78f0f514a6e3198055041502ce025805f001202ca8adc04b26b145668ac915b0d32455a13dc6850b5209ec94d874ca843088487b53eba5f640e6735874f1a9139ae97d8d4720720d645ee93eb28420f247355421a5f6351c9f5940aa82300ac12c540b875a0faa735cca125be0a7473553eb856a36ee6dd87571b7d40e697d8d47075a40e48b8c3c707d140e69f58b5b22e24bec6a386a91a322f7465092df01420a741a39038a2e34fac68c8bdd25f6351c157834722e1431602790c4a7d74bec9f58d46a7ef013c9d853eb87960eb41f440978022025a954c3d125514f9e09181b6a7c71efc05087f104e909ee342827aa7b71d6c6df489d824a0c6a44ac89d112904562ca8114a7b316b499140db893a036a13dc0a504f54f463b38ca0a7373a645ad538184ea0dc418b5379943632845ad8e311a314b7e96f8d18a6931fa43df533d828205f297dc75b25f54c969d38256a6434e9c73153178702098297dc7671b7d45c66508b5b25be02848b852f78cda096a96fcbdd03f6328296bc55b0a2505ce0b981b29def0edc73141df83be3bda74cc5ad1d314b0e6238e0b1599102609e84088f5f1ebc3df47858f0a1faa95dcaf31c1628c295bcbf11c1629c294ec49d08361222949c0b9201149c6458817ca4a30f040d5431d84ea0dc418e4f2f81623cba81cd039285646e2916c0811c16482e3d9878f01a538d605083c11c6945c6805942b2221447e3f487b2a21f07ac9a850dfa52e01bc74348698dde0c0a088c8690cc9040608081110035436641f8e3ca1ab0d4c1aa89b49cb3161c32f8e588ba717442e9502780f21cfa797c0af00353c9e07e801a9e0b0c04181803903e53bde163801a9de7372c69d4eef8dea0f0486f4ecd8f22382a764c2a9054a2dc2762c28b1d5a0a3a75dc03519e93ac602a93a49d5b01549d84ea9833a49fc019870c9d3f07ec14e910e813b02747b9911f0186402274cc0a103551c2e2ea85d10e1539761d68e5c9d274024745ce8b191a028c5834e9183da0972745c0a1014a2d1a743c1b3252e014c05b4e83a5260f7a737c01902a52e16154829f170939ae8878e67809e0822731c0a30b5606aa72ec25b05cf0b9c1c94115822a067a081c595020539660428e3d89325012703c65f1c0d38de3b38cb29c6b169c0d540938762024c12f4e31814204940d24e1f879e0e4a70dcdbf0ece35220aec03502b9372e1d78dca9c2304ac2d381a89c17162c53c4e07810a092240bc8170fd5380e1d7927e9bff02146b34df1877a4f6a6f6c3c1264924ae1e4892a9bcf10ec86a4d5d887635720e4c1c921b1069e2d381a69bc70ebc9f34b1b873a4f6218fc02716350396072831e90f7010443d4b6b87422daa39fc3a50e7d377e02893c89bb700a495d4dd380924c5a0f8c60d03e1228601388a09b9f0e8ca054dcb8b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x10dc7d68fb3050f00c403085430825083e36184ab025e3e7c0ac862f009e1cc47d985bf1ee60e54107892282b3013c8b7828501724f849eb412f849a3ebc30b8dd729ea1cc47d985bf00f63dcc7af8395034253dc7b294f129d6056406f8287079e04bc27784fd0e1e3ee2a7bd33f1f6553d6026804b29e253d26ebc24d1f5e375c6ec8431086e3eb47d980310b7e17040318413002213641fe8574a9eb1cc47d954f38e623f52a78c5bf03620e547b954ef8756065a203c617080d378e2d683c30dea1a143e08de2a9db0ea415a83eaa9d706cc1ca54e98b620f2c0d9400389e6000a8b3c2f722cd10162a284ad098a10123fec04d005a1ff2a73c24f02bd53961278ebaa68718849a145df88b6008c2ef869ea6bb0eac9ae54e3a07a0fb41d482b8a9c30f0405085a114d1537e2d792aca557047c9554095812a4f22a68c02d2101082e027820aa98b0e9ca6883e8a89b02b494f45058dfa14129e3c35d278d140e2d38502813b3d1c04e4d5d843235729efc3bd29894bd61d5903c96d316345b441c9873a0722554c5a915514a561dd93dea40f00a497a4b7987362de240ac3bf102913e61e284f8a3b3048c94a42e783060bd4a2682e6a37b0efc62c503fa37a40dc836826d207d46f68ec9207237953761d081928b3f167c2d0859b16b1136e26d8302a4a3028492840958022001c04a54db8c6a1792a68c37f06ea0c0200cc01900160262887c3ad04b6443c12f534b874e4d2a08ac3af022927060c289c095d72bac15494d0a9b3182433b54d783d20c1235ec41d08221af43058304a1df1c048774a8b8dfe2a2a176c3ad05d9289e0418a26956b15f42bf857b1569444688890fa9e4f00cc79354d580a226c60178062935f02140408a2a85df00bc8ee42e785de0b9a1a1c9af068626c2163c2c701fa039aa69c60305e153461528ad2a98f531ca68829d05322d9aa68cbe705462dea8ecc26f04d64762903c273240d533e2ee85d10ddd5336a66829f05522b52a66cafb053a2b62a65cfb3048245fa575cad905462baaa64c2191ba54e261dd938891730c0c36c8869917221a2a63c2a5053e0aa45b24e6f802239ba148c65f07460a4208fc013000e047aa62c5a7025606b21dbc3b9076e2d72a61cfc3031a42aaa60c33b07d152fe2ea8706a97b057c63e86f708e5523e375948ea97714b40938d0714b152e61619496a96f070c58a54b58286081419a54a18dee4dcc0cb46718bfa19c29d7c60d0de1142e36c86f10ba2142a9afd35f275e336a9afc6e929414d762ca819ca44f4d7c39a935ca1c7489c87184fd243952ce0468105032d4c561619314a96300ac9a8520b8012482aa57c16f036552b6004800701695256017805ea30345fc3989180859b1b7c16653f3877a4fca9aac5a9014a525209ac3bf0e0604d49aa9388a73f0e742c2939ea95705fc0c08a30862f165c0828316a95352a40e581c3146152a654c81bb1655520658381bb14e1261e116948085a7041c404942d06fe261a168c17f05a20b4c0ca54a7a5163322a52c3bf0269528e0508a689d330f0c74c456ba6e615aaa50c6e719a1527e7ba86f721f55276493827d17d10c5e047819884cf099c18b53338c624cca44ec89d27b1526ea4b87ba913b1ef440286ff113952661de83c51a35525e116839b0ee54c761d5931c812719b4049489d85860cfc44e54958d0a12323a4c39f0e91524e2ee9384a64b4c9473154918c1219baa47c39d28ce064270dd3a71c690b061b882c11c3609d218dc33f06354ebe3758da8a5b70eec9d74b1ba5b62c6a880d48f220232caa47c34b068233b216fc2c305bd512e4448708a6431bfca2541358b4a4c82098c67f251d000e09a80030261123622284990919519e0789466a91b0b241994dbd87520faa6ddcdbd1b755096a128372a917028c0d3548981723d02170c0f10dd60b82a43c6270bc952161bb8332a2030d0c65542d385aa0b4c880824285a30e6c16854838ff60dca637cc6f0f610d960198364a9030eec33f85a510290b463d687b30f461fa41b882d104854f1e09f93c6a8ff1d3c66e547d97d204fc94dd29b124d51ee3049474a8f300d4a3bc60303e951d601781f4a8e7180c12e54718bfe0bc20c8c39d0b0a03c40c84117805a045a708c3bd1c2151be2e886f0a8db00f43bd53f38256169c18d93f3035151ae159934aa8d317fc3785467a5b60b82a32c00b0026017a8b3c03522cd44468889130a8c7517ca258d1aa8bf1bfc3808db2a8bb3dfc7bec7311ef951467e087311f85245e1478917051550a60088007013115ce1e28572848f50a46dd9429048e36fca2e94299b7a091ca14540b874e50329f3c3d127cd15ae2c984770ad613aa9c0c3af27014f9ea2480b1009a06ba9acd359005e0bfa9d9c3a727630d641f45381820e261c4044247874e50341234449879250b2119c23301161122609c6030bfe0c120eec1dd18254d860a6936083bb0a8c5d641db83ba076c1455379a7e60c5a9acc2ff117207ca990c7030e994c260a6814900354bee1de8e62a5870a3c144862f2761482e00380b6a2e3482c9ac4247932a091c1af80689cd7027c9f346e38dc61dd2718c6d925a21bba4cad2fb1329387e38093b29c3707e41974d078f7a31be3d38162930f22e498482fe91730bfc3068302848f091c70d8247130e1d5445c4987848e) (ReplayFast.packedGroup 6 0x39941358219123504b61c28567036e1d0c3a0838b0ada076473886030bca189431183390a3623cc73a4003870a26c40258567009a06dc027801729aa1d0c1c78741071607640018e151d4639340968f030c064c442f282891d7e189413583391e1a0c5462f80a315f104b64d8804d29aa39340278ea3009638542b3838507161f5476b817b02591f560db833b04360c3c197868d95ae028c5cc400393620e14026804f0716000c21b84310bb20cec1978ba10d1a0df41c58e510faa392a5d0c37d07163a9c75087d582ee0e32346c30f04362e843a78ba28bb30df41c5812d02f605dc76a838da6fa0c0a096d4d50abe15b42f58c5903d20fbc2ec400393620e140258567009a06dc027803f29aa157c63093111c3a3aac729838d04ca000c76e939705ea0d7c7018e710b8e074a001c62102ae0c3c10187d526e239c40d18003025a3c6c0bb8e3e871b394c7558e1d070a159c0db8743071615b471586c30d1a0af4315835f06723cb428d8edd09fa0c441c64e2b9ca63aac70e83850ace06dc794848504e63e3c5804c6193620e140258567009a06dc02794d5071e0e2c2b682891e023ea431286230672146c7d683131d9e383474d88f31c8d0c4e1c2838b0672159c0db826f1c8a39547248dfd04d6121410b8b8084df09bc7048e0f1f6638aa137cee11d3a3adc75984fd062609bc6304ee191e63b8479b8fb3842e13f48ec4fad870a159c0db855f259a05ec1af8e030b8e074c72d8e011cea23cc7214fa9870a0e3c1448567036e38747638eab1ca609ac1c4835f1ce2068ca6643899ca63aac1c2838b07123b72780c385071e26c4025804f0512005c3a1874103b2179430181ed1d8e4afca634eed9de210b478844399dda10e4780842d1e1d10e621c842f1dfd3bb67748eeb08663bb27d3c5710abe17e4a7384749f4b1c7476e46998e421c4c76a8f611df5199632786990cc93e86028907881e703cc1014f5583b2180c7aa4f978e223caa7c7c1a31ce13df6a758e708d6f1d0c3a083fb29b5136e0f484dd09b51a8635b86a11d9d3dde3a086330e0914263a086310a121c127b8c72b1e013d9e3928efa9ecb3c2c3898f0c9ec31d0417b93ae8f2f1e5c9a14f558e861d041fd94869bf300d4127870c9beb1d0c2b883910ace157c77e8ee907f64cca6f5c9231cc9375e22d933098b7318437e8c6698170df41c283e707160cbc6058ed698b33b6c21b8ed698170e3c1c2828b1d7e3a8c7268f09061e09b41ec8c5894af3c643908ed883a7074ca54473d8e661c6477246078c0e10d421d8ee88c0f3bfc2188eea825f04bc76d45eb8bd610c421b8eec8bd73c0421e8ee889db1cdc78044d9a9d6396a241ced700923a72240c9231cb50a1e2e88704841f1d0c3a081d907f2183c2f241e584ca1a520eac6150c2e3a8a0acc7370e3e3b92097c7211e4502de3998ed4814f17b42f58efa803b12ac36186bf013600747da80a71ea603147bf40a78d7e0074255809b049a3f5c36186bb02b23e9c024862100964e347e68fb51fd6029c11e82ef1f29029e1778fa700963ed47ca8063042200248c88918803b12ac04d812f0d761b0c34b824d03aa0794025938d003a029c7ec8fa91f9e08642f6820e814f17a404d801d00964e3405380b70e623e9205bc04b0136086430b8643112622449738287016e3f1c7ea831f09da3d8205bc219009602da143c69301360fb4a7994c91efa0f7424140a78bd2026c00e8491014e086410793970e663ef2107c04b0c2a190c44880b7a33e00248ee40a7813612041778f86803b012c9c6820f003a3e8c2188fa0803b012c143807b003a3f1c7b08027016e4e5c7de80a7267e3da205bc2190bd21f4c3e387250e663f6c7de83ef07fa3e3a00ec2190bd2012c21880b70fa61f1c39287331fa23eec0bd83ef00c23e3400e83fd847a4caa05bc6170432012ca648265016e0024030842902f63d9c8da8fba850f0a1c21884371f950a1e7e3843d1fa9083e7ec8431086e3f3c1438fe483cb075412684ab013604bc35d81e5041e136401884150c160ff43928fee87fb093426c8031082a182c20e83fd0e4a3e6a26ccdd7086213621fec24d043e08f43038fa31b8e1f4c3e389191f8e1cc41fe4607886210dc1fe84d9818a3dda1fec031082a182c7d680310826163420a860b0b7e0a1c26c801107fa1c946fa8df90ae9083e7a68431086e3d2c7a886070e4a3d620f2c4ab0136124434b820f043e17bc24086170082190c7aa8893047a1f1c0f244818bde087c7d48fa3047a185462d81e4841f12ac34b820f1f523d547cb8041083a17b47e7420f8d2e17a42408fa31e9a0106020820e890317a434b84811e8a086402484071e820f741ca8dc309070a6460544818bd21a5c021820f018a3dc2107c21904d6101a0eac24d0956026c09786bb0d2e05643878fb31eca07547a180c51edd075630a83f3013612440ea821f0bde190c449889125ce1f1c997873d03ca08f46f58f55008640b420f84810906083c014840b25d6376a107c20f0e623f920f2cc1b14ae30740f2932b123211142c4839d004a4e6422f4fb38e623d94218820f1f9600c420a860b1f5b1c947f34f9f847a3e4a7b2cf4d1baf03147bc470f809e26c2107c70f0062083a387c04f00c2150c209820f9eee03147a5412f8d8612ac1268faf025e3e7c027820f0862)) (q (ReplayFast.packedGroup 6 0x17663a1804704fe00fc06188bb103a4cbc2ec427f84fe18bc34a45d980061d042ec934309de178c429873c8bc73d8417787251c510c9e053826f04a2182402385e30bb20ce419385ea8bb33aac39287331d6a3d8474e43278672000c10c82171dba0fbc48d8f2b0bb238fc1938f2c8bd73b1c74d821b0e4a3ae41f78ed08bc71d042f1850d92ca1d3c4b04047808e15c42b3855f0ada0bbc71280c71ce9120e025802f0abe4d449529494880b1ac46ab4313849e0c4c0f792a5013502d63a19490808f11ec0018d610e9e358a01fc0a704de000c3a1874103b23bac2028ef10c0600fc77a866f0d723be423d84d90bca189477e874b1ac500fe2028ef1014e3bac3a1803f0d2e1a743298ef8807f029c77585eb1df211ec2f58ef90c32029c24184051de23bac13780031aa2143422b88a31bba20c40378657268a3a8401f80470c523ab47259495027e02d22f5c4830cb610147788603014e3bac1378743071e1d041be81d90c46179400781f30bd6377412f84570d8225722f5c4051de2180c0ec87410e86188c2f2800f03ea07cc48a80a704de0e3c2af815d292a4a94887450d880a3bc430180a71dd609bc00181d91aa2115c6ee815d1d7a143430886230c523be4750864f275914363a187410bca13664b5874f12dd120e2028ef10c06029c7758e130192030c75e815d1bb910160538eeb06720bbc70984051d7a030c6ee815d0c1a3bec39684831da909463a1860904a219da241c3ef1ecd101611182191daa3a8402793a50809107e021847d2059101634c8efc8673000c19c431f9e4a27640024313849e0552011c0231bad02de3948ed8814f02dc28e838d016e1474189855f0ada138c0538ef11e560c7c3978edc863f131c2fb851d0832000c2b3856d178238fc18f88230f3210142898e5309e62e943748da6880b00bc3e540a7816e14742b6855f09c600bc0018615014e101477d848322ea395c3e58405083e02da241c00310564b9c18f8e411782107e39b8ee2880b1cac05b42fd861613bc0c440b785fa1c9405b432d8ec21f5217ec5eb06263cb478d80030e82159c1c282fd0ba21c142868f7c85fb0c4c3418f1b016e1e54370837d07160c0ca3a40b7862602dc4d88f1a816f1a0c17e85ed016d0bf60018567070a0cb4449889125ce2e8417e91df29d639da17ed32f0bd6000c0ec860d05fa101477e932f0d261d0c3a0890917861794319862b1d423be432b86851ba51016306861500061d0437784c50816000420f84ef080a150c034432d9742185434180030dc60bf432187630eae2f8a17ec2fd0c1a185434185eb00061d0426c8ee51daa38cc01386ef098a102c40e932f09060cb47bb8e4909de011c20f44838c2a106400183850716120c20f84ef0e12477c19744d98006159c1c2821b0e1e477c26c46e38e663b8a341d39718b10c9e77885f7064e3aac024862103ae0fcc2af856d01d2133445084eb103a1a4c9978c5f2686195c31584ef1e521c2418582030d0a1a0c3718dae864f1d0431983270e0d317e3a087050e0e13bc19393431d5531661898f611e421c9478d4c0b8e4a3c825e0c02f05eb0bd40ba811da8ca04725d0cf21071b18341c647d58faa2eca4d8c0030ace0e148ef8f7c8fab2eb43a98bb08c0f1d0c13f90388bd71f5430385ea923700e496048f38e260e3479047d5862617647b08fa48c0f3d8437c873c8bd70c4c2ecc7191f2d11d6371881c871b1d0417e838c86732f0c3a78bc08627180c20c8743071e1d042b38385071615b4017947724c20bbc0348063009a192c3878293122a1b2c312851b06723eb41898ed30e3a3ae21c6d4570ddd0e26255864a84df15c42af8471120e11ba096c5710abe04b40af84710d8a11da096c38f0ae20df42af866d08ea1b2c12f4003a9aa00bc4d8800328ee51b40968f030bd601a4027804d1c9a3a8c0258e150ace0e141c5817b0faa3b5a096c00328da00bca3b83851362012c2b3804d036e013c096806904de3bc448d8e4a84df0e141c78289086210bc7638e1d1d563c6c135817b071104b6a6a800328da00bca3b81ef1362012c026804f049e04b42188e1d1bd202fc738412d8ace0e141c58ef11d42384c72585eb272e1f5476a4003870a26c40258567009a06dc02794d5071e0e2c2b68003025a09bc21c838d0c060bc443983390a360a4c2ec842d1c2e3a9472788f31e2917661c783850526159c0db8ea11c26392c4798ef888733e9c20e438d8c0e3bb2137c00329aa09bc301860f0c0e3c0a137d4d5025a26c40258e1500063bfc01781f3049e030c6f0412da9aa000c137860708720e141c789b10096013c1448567009a06dc00b87430e820df42af838b03b201a47d4817b02ee180c1f28303254a179437786230a86074c6058e5b1c0204b4721426f80060df41c581e900d2043c62c826f1d8210cc761817b071909be4d8804f00061004307820f00d231645d081e9009601342ec826e97433a942198ea702f62e82137c069070a0e3c1448567036e0e2c6fe8e17086610d470c8fa902f60bc429f8623065e09ba2eccc591362000c107806908020e141c7804b009e0a242b3804d071609ac0648e4f18be121478a86231f521f542ec4c5f97020aa410b8c6b06be3b6262cd4d51362000c0258eff1c2a032475f4003800601a248dc385071e0a247508e131d7a) (ReplayFast.packedGroup 6 0x11c248826f0006159c1c2838b015202dc02e842929d621b422a8e4319e6396c18a8e7e80bb00bc0018567070a10a4a758e73120e3732020c001008e12441378f25120e09446f480cf1d8d0006001804100023ca42b383852626248c73840018006159c1c280011df24c4c6f5400180a200bc1c2838b03b2000443686b70c1a02dc02e888505163cd205bc05101520194214817b066501760ec80010d6e1834023845300ba3b4479a887d03b21adc3068e291e42011c248826f0ace0e142af85c51cee4a5c2dd8bc7167e088c0d18ee325ca395a02ec1d900021adc306856d0abe138c0238453092209bc028802f00ba13342638e3b05ea39b4761837d070a02dc76d811187ca0f5c5d3405d8c6a2f14215805d0e5602de76182231db501762b3856d25ca15a2000c04708a61aac017865b07f6124413780030e861d040ec805d016e18b42f2860d00023ad4088872b1d4d044675a80510abe15b403d8e2f09d6465a000c0510002086410d8ed11d721cac761817b00c9000630b862d0d5617a43a1864311264b9c7bd800103ca101a05bceb31d9e1b3c10c8bc880bb0174023849104de39d406380cd1c4e37e46f9405d808e114c0018567070a0174989848080bb011c248826f0006017410d8bb480bb07643a0874307f618b42f2860d00a200bc0018567070a01749898065124605ec730405d8e62302a020c0470d3a19ec32d849104de000c0ec802f022202dc14a86cf0082114c6ab4041852a17a4028869d0cf60fec1c7837d070a157c0f9824f051e384c02e80411d41093e037935100be006c07d927e83e70a5432d838f06fa097c6ee8457047e30ca05bcfa1022200bc023869d0cf6196c248826f070a076435b81f3016e093c75e86cf25a6114c6c88c870d0a360205bc03f03b202dc01781f3046a159c1fd81d90abe1d0c2b88391266617a4028804708a6199444d930311763dec6fd80270e3e23cc03d8dc8822300bc023869d0c9e196c0018ef10be6114c1738ec71f4207cc0ae8235022237a2173c67b008e12441378003052a1b3c6ab4047807e011c173833929aa3c0a19cc6031eaa49840dbc1b71e110b9e01f833929aa3b5c17384ec867353547b0803f1e163dc4173c0030ace0e148ef94eb1cd10a2e3958f1e836f00bc33d8003071e159c1c2870f23ba018c7518e15052601341398c79036e028c57e420d841a0fbc7b2427f8ca63c22136cef50c1202de34c8df4808f00fc77f8f551e22011c01f8eff1eaa3c441fd87430ae20e442b3855f03b218349998f6114ad029e3a194d8808f3c5c389872b1e321424787403f814e09bc19c803f008e02dc788826d0e4a3c5a088c111004509b62f680030e8618341458ec104a205747898de508b6008c410889905ce08d43328f1504fe3a9410d826c85cf1834933428b844609b61f78ed8816f011c19c80a704de180c17382511d8202dc7b08ed9042e4efc75240b7814e011c13782e704a23b044838de50182385c78b826d016e3ac43888f1884db011c0538f1704de180c17384051e2a0944760803f0672000c1c783850abe15b4752828b04da085c76c92cd1c7213ac2668c7a85cf180c023803f0672029c13780030e860e3c3a083850abe15b40ec8f1305ce3c5430c864f083e179431286291e323a9423a8de51d7651e41278ec1051609b410b8ed909060fbc9668e171e2e38e4275848511e111d60eb85f307e6008c40e932f0eea1bec9a1441f808e029c78982e71e2a193c01f85f30c0609bc001800f19ea08d420f815d1bca116c011896512b2208433e9430883f003c67a8047014e3c4c1738f150c9e186401f85f3067209bc1f98003071e0df42af856d04be107c76c92cd22ce38e42758f17099a22844ba88c708e9107e7608603001e07d400b838f070a085c7528483051e4c3a173c047014e3c4c3018743071e1d041be838503b2188c2f2800f19ea0b9c3608ec104be107c76c83e707b2251c3a7894a883f011c01f80a70abe15b496691671c7213ac78b84cd0e8a25d2173c7430ca5011e01f80a704de1d0c3a081d9008e0b9c3018623122a17940078cf503ea1014345838f06fa1b0412f841f08a6143220fc00f0abe107c43a92a526a1107e710847d09b110163a186b90cdd0b9e01f82e708a611542028f25120e37a2202c405008e00fc17384550952107c4838dd90192371220fc405007e0b9c22983391d96088c10c8edf1d5e08341f780050e263cca202c03f05ce114c22a80a704de09447928def02ba18343928f3285cf011c01f80a704de000c17380b5083e3c942ec84051d8d176605a8f250bb20a0434845d98c0e3aac2f980031c3a4b243da815d105637a49738022883f0b9c053826f00061acc6ab43278e860e3c1c2868b0d2218bc14442e7808e029c13780030d2e0c9c173890704a237a420f8dc509530ce443e84a9006a4772254cdd904323752173c3270d2e011c19c80a704de000c3a186d504fe176420f82ef071e0e147048dc50436093c70786f705ce026a20fc47d083e361441688250eb212a22eccf251bd200d4127815d0e1a183470e8f2b08fa1d146c14327808e00fc053826f00061d0c06183270daa09fc2ec8f251c3a3aac2f980230502012440e932f268613bc34a862b1e5a21c430e8e531e3617ac7b08f2b0e8a35622f5c38507160cc42f1c1710d69))) (q (q (ReplayFast.packedGroup 6 0x179639c85830fb1177e89a912f0e3e44c22edc3d111510c5618a82568bb3106c24745d7834641522e2c5c51a390bde0c082f68b8b1d3c68f41038756164499c85c524fd014e94b805302051716a74800f1b8506d62d881b48b7706fc74c41a99a0e06a22b8d44d0de90fe62c280f107f1003e0378033001d000e2fd84c9000515b602b92fe8327034c94081928ad306ec74f400f801e4a6205bc00f016d077e00781de8203003c0804511801e4c22204c00f081114360078f2e8207003c0814509801e2a9a27cc00f0cd113b600792f08037003c00d42eb801e0bac018903084a700c420940e381c605a4016825285b719e49b184e485b3000416d8e891d2e0b6471642dba66e0b5c16d8e3289b718a49fb44d989b2136c64d867d193d136e34286811b6d13666ce8c8b0cfe3662269c21116c9132e55189c91989131e1c3837905fd00f601e815f1fe21dea0c3c00f030e02f2254c35b21e5123627e914681ef0f3c09f835b01ed09ce88c916b04e6406a241c3cb29d912061e394ec8497092c2de4457910e115c10e821f0422471222bc457042646fa23ec27d08f911fe0bd816f0a2d11f6a42910888570eac884438f871e10aa23dc3cf036511d6000825888af46e410a91ea88ab489490984312439114e2ac851a88734f4ca76442b8002096a20fc3c108171ebc0d544078afe073443c4405814a1232089c1130b790ff61e094a287f7161437592ae87f306449f684d287cb08b40568eee87b3125ca02439180ba42221c6d48305b90c7e1d3831e86730b0c1a0870127e50c9e1a381fb238d0c7e162835906050c5624688490f590c4e063839485ef111424c84f885eb0abc96e42e783763d02145c05f219504be09791f684ff16bc289426f872a16c41e594ae84db0f2c982425187b20f6c88e424f8b62089e2c885c6844717d41fe4219847a2462107c3d1111108362ac927e83e713f47b54017842e474a007c00f002e018a0f2c23b1fc907661e8929683ab0ac47f841b7814615ca0aec3d103650566266840c825f482427e90e0825b17442ed867282230eaca0640c78b62171a05bc3ab020502d69f0944a814f11541bd405f80be432427a914e80bf13cc27890d080bb017484284c72119017626584c92281011e27293ef09cd00fe34e864f044d008e3008872800700a420540018046000c01f8f0f0002083ca36805d1db20bdc78b872b0e2a011a02ec7230e6e011e78c86251e2100fe000946d0c1e00fc17b8047083a0c9402e812d0c95017639a87311db9011e01f800128da008c17b8edb041e1c743998f230c4a3c6a01fc0230002183c2af856d007e246c27381e8807f00040f4800128da0df41c580a70605008e000946d06fa0e2c9cb84da80070004a36837d071602dc001937d09ba4e5c181400380ba008c000820f007e031c3198003022217e402f400380060004063820f0c621244315805d0c72008c0af8159025e02d42fc918b008d05665e7874f179902d6000820f018e18ac318805d0c72008c248812f0bf21b4c05a412f9e0e11ec798405f80be3a6c10d8eb882233abc10d8ede818f017401f815900ba04bc01fc0b70002183c2af856d07de00fa05bc1e90001017e10c82231d390176a6a802309220004107946d02be000c1c2838b083a07a421c805d00be3c1c7818ebf1dae19b431186250c523c2478683311d461a9c1888cf880bf017c053c10f00d1017e1be8567071615b4181937d00be189432585110cda0c7c76f87231e39017e76e8ec71e36017c75586330e463cb202fc2170c3e2234796862b1e51017600081e9083a183c2b683ef12364e5c8d040478d422efa011c0010046057c32d838f06fa011c12f80a70922017c36a8326804700040af865b071e0df4023825f014e12441c280230d9e02dc02f828f00ba323c5e5829d1c1a031c72f405f800251b401e83f9071615b40ec805e816f53540db405f809601bc9a7805f260e102479380e6814f000432d80470922083c31186d10c95017623e847b1c4d011e24884390001010648d91a0807f246c27340238d561a747944001808e1244137803f00060e3c1be81d90002180c7aa8ee9005e4c6ca3b802300823c1c12f845300ba3c246a88483016d01763a187410c4614342f24041807e3d547748603008e124413780030e861d040ec8907080a378478484550a1a179431285d71e19008e000803f1eaa4c6c11a8ee90c06011c248826f00061d0c0ec825102ba3c1c6f085f308a6008c410889900821a5c34e827e80831d0c3a093bd1e12188c360895d0bc90006023803f000201046f080cd1cd10106020802f008e1244137855f06250106023803f1dd23c0c02e8f0708a600bc248826f00060df42af81d91d7e01046f080a71d4608646ae890b1c2a012c12740b788fe3852053c03f008e3ba4781805d1e0e3afc229849104de0df41c280a71dae088c0888e68814f00fc10640418d5617b42ef80c100823c2443e8e1480bb00fc7748047092209bc001890704a202d46f08ebf0d2e22ec973889301823854020887d1e12184c111820d1dad010675181d5014d0006000805d0081029e10c8de680bb00fc0ec826d00ba0fec023849104de1d040ec838d016e1cac38f8f331e7a02d405386310cd102de1fd87430ae20e442b3855f03b23c7479086090e264ccc791405d805e) (ReplayFast.packedGroup 6 0xc89a82131226209c3bf87c522be45b499785ff007e21cc988914f22d624748aa4003804a0114886801f22864e5c8af800326061324074939722be008c88c8045221a0084894801f228617ec01281d707e2192c98886c10d8e45548b580050b9616e430d864f1aca173c27482470dae51a2022c025003e450c301802f269a453c022915f0092423c036817b07de0194324916d0096188c450901b204645aa036c04522be477c868931b004a008c88c9135066a0c3c5cb82172252192c15a835319c90126022879522bd01169a6914f005e00940119119003e450c02292cd07de423c8b688a1103a4cbc9a187cb00bd011639a9134804b007c8a1802522be10bc9a6914e804b01248868603004a008c88c9397226a012488691df21a20c3c022931b046a00bc301801f228610b4310915524c247748b582732036121410187d3112e01b410b912929ca238c7c2800508b617cc34d93bc80db008c88c913523be43441878335173101269cb91350046446400f9143004244a401f914f085a038201fc01f228600a401191190426014431387cf00f64dd4868908f22da056c06f84cd00fd009e401831a80471de47c280232036009c0619154804f4c44060912880471de47c2801f228639ec350910d0bf618a4a68908f084a21f4894916b019e45542b0800508b61a7c44d930326ea009c8b6401f807e459400f93c52231007e00f803f22ca202c8af806d229e07e402486210ffa434402f80e32252029c011901b22d609cc034848502ea108489a8833061e03ca071c06d003e00fc8b2880b22be1ff402f851721a2008488692cd226a085c341406da69a459401fc01f007645b439691352722007e01f9135003e010e3999164807f4e5c8af801f0e62459200fc01f2252029c80d803f22aa13840608f84807f029c80d801f019244a200fc0a72036180400f931122aa4d343eb93c510e64df48a7844d04e645ac8b6803f116e001201fc6a50c9e1d142f8803f112a198200fc0a720361804847915f269a00c4439914f22d60fcc0218619090a038c27090811f0a4464031801f00da075c02690d100be037c3be40e3a0364d348a7860110e645ac8aa84330f3a20b444f80e301863e12071d16b20360c8c3bc800504e600fa070d31122a9009693a914e804300948a180212562453a053c03123b9009601280e122a90096012901b0042453c053931322d5029e012901b0422186c35380e3014e3e1401591a504324592071c021229e014421d930122c90386012901b005200848a78211251209348b2916b01c221543e287c70d26224c321861321a210f4351915e81c308d411e823b000a3e142359376804b00848a7805101824f247c2402181c2087c3108049042200948a180290bf610b4217915522be4e5c89a80e30fa61f1c010822312324a147c28005046a45b4362846b025a4a82071c1ff10f646d4132901b21a2012c9ea8428804b087c30080e10062105c262821101c64554219915f08524e5c9be880b21a244d48b6908f004a037c0ad807e81c7087c3008049042203d427080051f0a079c3e286930a3249848b540e1843e18840248211052a0784100915501c2450c07a84e1000a09747c285ed03ce1f14349851903fe45ac15086bf1849038620c821101c2038c1319134843f45942f78363065218841088e791cfa08048aa82fd0c8a087c3e287cd0d5a1a4c9979303000a371c32b934301ea168c8a1837b122211642278497096a4c321b1d1650c42084421a843122aa450c17e803100c6191402587c520361a4c43d42fda2ca3e1417e8431086e450c8af802b08ce018c04b9429006e16541d884dd24fd0bf67c285ef0c4208441b18693246a371c80d4201842222bc80d804b019e3e1401592350f8a2074903938d2285038e071908f1226209c3e287cd22be4cbc9819343122213bc26281710a91038e310804901c61f4c415820105fa4d0a10cd34d116203868a7821101c24e5c8af851700be2eea070d0d10bf6084473c8e7d226a0384746830f0fa61e5c97387c709ee13ec4888ddb04324c6424c85f68d6b1cc48af46b385624ae20a9c35d0e11002e005800702a501061f78040843f087c46d44c18a8205dc26087048d631ac45d9876717c51ac63a7875b176114162d285048c63127c31843fb81e20fea0acc1852551009e01381588ccb168433246718d7219c2355c5ff26c91a86000879e871f180ca3a436d86fa0e3a168c3a105a10b061b682c0863b0eec18e469d8a522aa234cc39b130d1a2e2d288148d0707e48ec4677877a2272339c3491c3d19be2d1929c8cd30e8c703434587860d12332c1c51bd9194e3b6875917c1024e11780928c2f0a6430b4643808a14648b5937b22c1036624f80d88c6b3eac7df86cb28a118c614c80a5080d18be1ce82568c3f150499e461d8d761b2414646178c1202843d7451582de05ec28a461584c21b2412c46119c36382a2fac5f51f0217b62f68f6f047a3dca307c1230a01063e040818e8c1b1a14056928e8c1316840e2925085f30be49d04607a1ae40748cc45f98b020bda2fbc581088a4b6205dc299017509068038241202d17d62f69107047644922f6c241047e43e200ac375065d0036006801500c50c6e161831a892f125c4f1428f810a020c53041db851e076c28645eb98de3a4a2f4c41b2785)) (q (ReplayFast.packedGroup 6 0x13fc43587570f86260c25585cb0a86234c0dcc1b914b10fbe13a85a502fe53a409183ef08b215dc2c588671076125c28e89530886124417144978aee370c04f83f707ea4d4c24889530d3a25a2235c3c72765113603085091276250c294832887df1cec1fb83f50b4a219422c43298e760fdc1f983f50b4a1bf49d543238e761694276427580c203be3a7897881bb0f1c9d8406180c214f428e80dd04ea0ca4077895b088620dc42c831b12bd03be194827501de018429e851d07e20fd41918443106e20a41f788e7267601e422f858712e50fbe1f883f50106162422f432381de018428e83f107ee1604226885d09a203a49dd83ef09ae0c8a226c32904ea018428e854e865309d406e80ef00c2150429e851d07e20fd44a688cd12a216044a983290636237c42e84f7267509d606e844d04ea2532226c0dd094212744ab40dd80c214f406e80ed12e21d5c4bb40ed8b1e010e2d7804281bb01842a0851d01ba03b4194874f11a903b606e832310be1eac03085410a3a234c07681c702ce2432191c58500c2150428e83f107ee134407688d281bb0374030851d11be0c8c221883710b20fbe476831b87e20fdc18d432381ba237c24e88e481bb163c2d7832307de03bc2c7919d01d24cec03c810300c2150428e83f107ee113426882630a9a240c4a988d3037e1bac22180dd125e20d414a9291251a4c8c49b444d90ae2124077810312d2240c1bdc5ab06f50fbe077858f233a03a408180610a3a0fc41fb858309a2217441d94010886160c1ca88fb03020d8e1b1894e864712442e440ef8a1224ec19180ee86df142449d8323893a24fa077c509127e14241b788f900c21504465853d128214740a7893301de16a44a440ef8a120fc41fb83f307ea0fbc454809f0912212c42680ef10b20c8a077c5090b2225142c180ee87df0fcc1fa83b307a2252449286ff0d0a213a1b7c0610a82142446581bf0a1217cc4a4436387ee0fcc1fa846b014616ac1b7836280c30184284860307dd10a61f883f707ea161c2ff43ef8a1201844a442758932253a030c5af044e09d42ab84970b5e0fc41fa84291b862fe404f939507de0184041845f108e1e4c06a406187e20fcc46f88e7119214cc030442987de186439d84d50852235c1e2846b089910a61f883f707ea05fc04184288c33241447786191309113622683e511ca25a447f861987e20fd404193a30ad1155e2d785c70b1e258c2d785c70b1e257c39c859111c205fc9ca895b0aee125c1fb83f512ae16a410c85570f761edc0db8ae90c3517ce1e2846a8a730fc41f981570a72018224bc5af044e125a27bc83f00f2117a24bc5f30b5e14241f883f707ea0fbc24b873b09ee237449d893d02fe1284041845f107a203c2d4893e89ef125c2d785f307de18640bf81c70376186c041873b07e20fdc1fa84f71022172c41f849108bd13de2d484f709a9186e47e8bf9119d186624b86138e9e23b224bc509129223bc24b81bb17f22412301c74f128917fe32e93a88bef05fc47243e587ca23b42c4895e8be716bc2e74497892e23ba276c3f707e613b22f8c58f018d13ee27d897a8bdf182c19245cf8b1e171a2cac9790a56254a28cc8d512da24e44aa814f079e25ec2d185188a9f20ec221451987ee0fcc1fa852b088620d44248861091239ac28044d58b5a1352030d13b00c2451a235c0a308d5144617189048a1b086497e444387e20fcc22145098eb61d9c4c240ef87e20fdc1f9883910b6134407480ef1c06110c49640dd87e20fcc06e844310721e32030c03100a20182283c17f0fb10fe637583f889f724e4384806489f31e4481344f797f22342276c21910c61402194c58b07e20fdc19444e190ae133a26bc58b07e20fdc37384ce86531b9c0e3832915d113562d488fe897f241408188ee892f071c46a446b87e60fd42d592f91cc511661fb83f30dfa141a227c75712cd10a6967845e8813169c0c083f707ea148c2f28408884b0fdc1f987030a0d10860c083f707ea169c29687d90813218c175430d861a1dca1f7c5770b8d0f962c5858711c10dee1f983f5014612221b1d36910210ca69e687b085fb160c17e432391ba161407684d086371b9c2c184ce85fb0fc41fb83f50e721b9c9e6881285d70fdc1f981270a0109d624885ca84e70e9c9a0426389aa153c26b424d849a02940508b48849b323c0518b08847b26543b889950eca1d646a7423b8512531a0b2c1650f520372111c22f06ee0b2412d86b3006a006a10fc3bb03f60a7413a421987ea0fdc3ec42118a9e153437e84fe835706ac106c7bf0f1e0352101c66d05e90806116829913a107fe14c822d1cb2205c33441f9848e33020f3c3b10339003e1bf92bc801b00340074053801a014a081c00d0205077e00682ea816f003405b4101801a04020ebc00d0a21056e0068408825b003428640f3801a13e2071c00d09d9038600685088037003400d40df888a19ba061c5590365029e34283e480ff16c44fb406d81423d02032c701000501260f182e4808b1bfc00140438956172201fc4ab0b9500e60af803909d100960f581de80471a5c3b68dba804308340d9401f859212fa001c00322ca1ad400f93972269007e02180038006423c9c88045221a008c88c91350426000c84780250ffa49f4868400380464464022910d004244a4012801f2286) (ReplayFast.packedGroup 6 0x12ac2e585c90a3a16641f9874f037e327c92887bd0f4e059c5ed43f587e606fc3a783ef193e36246ce83c1035716ac24c81aa87e71d3c5ac43f18ec61d3c6db43ef8142028c645420d841a15ca1f2c7af0ae50dee194810304671d3c6a240938562024a096c12d0465045603c811486df0b0c9c443639a221c24a2f8002808b011468a4329863e36cc3a78db086471d3c6d9431f8eca0c6e3ac8db886170a7456f42fd84223ff2175caf105462b7a171c6ff163909d613a8bef05462e0a13ac299053a2dba133c2c529390166a15820900b240a2111c3d10bb606cc09b812c843303cc11142118f761ef43b9880504cd02b622286f5015a1a1494f41ef8b1e12ac171403983de4e2c01c40458e1201120dcc60b082106461e5835d17d204fc99483ed06ee0acc94d418981d60d44959408f879616cc0c4826c8117022c047801a80df01bc025802b0035062600681b281df0f4409681ae80c303bc030898100c21d3c4bf405387560f2c029412983ae0622077c75901dd030e1e580c3233903be03089850eca2602030c061032225ec10881b9032203bc094830b07e60fd44aa88ef097e0eac4b680a31be2248449c812726522352108c1910616084428f8954837306e4108c191089906e60c881b90b4e084410c8275024e235213ac129032206e410885a7043204ac49c83c702460c2c2c2817f06ba4ca41bb898507ca0cca10cc30b0b0a05fc276873913090846290830a83730c2c10888fb0a4206e2108c30b0322147c48281b9832203bc094830b07e60fd46e194e9013e048c490896c832304a418583f107ee1cec13a85a5042205fc2c282eb10ae06440dc851f0646135426884cf02461c0c07480f10dc253a447b831f11e906e62d2873b0432218c094830b11f653a40918323084a148c49a93e11199064613a85a50e760c2c108858502fe08643dd82eb0f5a04a40d083c503720bf41ca88cd1c22064449a941312590bf61088275061616140bf851f0651084613a85a50616084417e88df11ca147c1bd88df02520fd446b84211b86219c04f87830cdd0bf617e858f042209d4077812906160fc41fb8103233a03a418d88fb0a3e13442a7885c863704a417e858f233a03a4108827501de0c2c1f883f703020bac42b84d10a3a147c189836285fb084413a85a501de04a418582fd06362534470851f0b22040c1b788fd0812233a18dc21104ea1694094830b07e20fdc18d818107de20f4420886110b610842c88103233a23ec074851f09a11086094830b07ee0fcc46f88d70a3e183ca7443ef81de04a41f883f508ba117c32e865f00f24cec47588d90906235a18dc21104ea169439d80ef02520fc41fa82eb085220f422e845f0cb6197c03c933b11d623641d482b501f253b217ec12907e20fd44af88ed2676040c03c890308be0604175883c84230c2c2c1858112be04a41858583042225a42bb82750b4a03bc1fa84ab11da0b8c94581111206247c49483c501460a64342822d0fe90846227827505fa0c2c2c185a501de0fcc1fa821110ce1e0c243867d13050bf618585830a3e254a108c27507e60842077c30b01de160c4a9849d12d103be077849712a903be24885cb0a3a0c2c07785c90b3216c418d890503020bf44c2431b892203bc2e485b10b32172c28e830b098a018418d854906de0fbc0bf832887df235c1bdc18106510dbe094830b07e20fdc1f9919d075603a499484d110ae218417584ff03021c0c47b431b8e760c2c03083f707ea24040c0881310b60c6c4bc40ef80c20dec077858f0922172c28e837b0b220dbc194437b8b1e0dec249896287cb1ce437c84d486f7163c250895686df05fc47084930bed04a618580610a120fdc1f983f51276250c28f81291196252439d85a506de23e42d893e112661c0c27f886306f6124403f85c911ba15dc283437b8a1224fc284894900c2250c09488cb06de23e49f08933061624ec28f83f707e6169438184ff0f0222fca5288670f060fd42448685013e176c492436f86de142449f80611286252449d83f707ea028c34e42eb87ee0fd439d85a5101d04a618580610a12250c49d851f0252219c41d836f088504a60308509128625242d2830b1276147c1fb83f305d6140447c8123025216c41f7430b87ca14244a483e508b211ec47789850b1a0c2c2e5854311aa01844bd87390b161084288430b930a0c2c46a849102fe1ce42c5837b16d224121bdc06112f6255429483f107ee0fcc1fa85a709aa203c41a871908810c2e1858955038e14e2185c06102ae12442df84d7106a21240e384fb061614644b6837b1209135e4aa806112f614ac248844289ab0fdc1f9850c88f70f944bb445987ca11644bb8bfb0b22062c23d85c70b9612fc46a89550b32124429582eb0a9e219a23dcdcb17f616448ce818b00c20fc41f984df09ba12fc46a8931130a049c37490e700b6490222cc3e5089b01844bd43e584ea116426a847b07ca113426b874f12e5135e3a78bfb00c2240c46985950dfa1d5c1e282eb13061e0408888bf12d224a4342874c89ab0f94309447b87ca1164081861288b31424301444d80c216942d688e9020624021f7c47b12650f960bf850907ca11342c5894487cb09d40c5817f092e14a419483e507de1d3c22c44978e9e254a22cc2750dfa16941fb83f312a625cc4818529078a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287a0f3c08900ee15740f341b78b6a08f208ec02d0239059e7ef8fc9099a3d8a046c08d0035036e340936a808b011406d8497036e036c0228233079253b40b38db48467135464e41b7897e036e022829501b60c8c0db823304ea0f241f883ed02220d740a984210006109417581bb14b60a8c5244421889e0a8c1f7430b9a8a1bfc67541b78646011414a80db04660ea48848709036e0f24a76830b0842000c276844d03762d541558ade89db0f2435484258b6252ba210c4d705560fba185c4ed0d5106de022829501b608cc1d491090e1206dc241830b0842000c0dd842501b6011414a832307da13b60ba93ba89af36dc37f8d1288f70b0c1a0948e88b330fc1518bd4889f13b4621444d958a0aac524442594de0a74524430b86162c12210c429053a0fbe5cd86ff17b506de0db8b830556326a0dbc2a1053a2f5a010c13701f60082022c0db0652113c6208421089a10940db8b5707de2b1c0dd8459193a0acc1f6835d008911660dd84591b710fbe5ab81810c7a04441d58cd7193a36e49948d9b07de0e6c11683c10e7634543429314836f1084226842501b60ca42278c4102060f2ca7493e103de2da4563942d1a2a026c0db8da719ae03c49cf82c30f5a11ec64e82b307da05ac7af447b874205fc11683bb0f461cec6dc4459814e366a227c32901b610941d48db9089a0ad49f28483265232745ab8d150e12028437f80b92085113619484d6884b0ca425f442186520fce18d8db08653036c19182330842062c21283c906520fc415994ed07da4afc1ae8153089a150c2e584ab013606dc1f981bb1ee5113633c84fb0a021134907432986460fc40f78328818f031c0b983ec884b108419180db046610941f881ef01720fbc22c83f30376113c3dd8ecd08f511661d482b526521162286c1bb000511663849009208611360dd82e2884b108411983f106520fcc0dd844d056a11ec22c8424889b0fc4194842107e6113405081bb25250ca619182330842062c06d83cb29d24f842418b69285a026c0db84fb0cf23edc28686c91fde02d423d8ff30cbe0ca2286c1710b95108621082330a1a04441f8450d864608cc28685190842036c5fd863d277613ec33c80b907de51142884519820607bc56287571591143619182330a1a108419180db04662fec31e83ab09f619e41f8844d07e64ca40508709017241fc8208329056a518423d45118d22136483d450d82061082119c767046514260cd87a10a0f0dd486f445f8806117a280c67909f6449a086c10d02f913ee37486e7199d13e61d894b289ef022c97143238eca0c8a276c6ff180513765458ac888ef51b423b43ef87de2c140528b44890f4944221d3a7198510a664f86ff18b50b8e1718b588653362437f8cfe84e7156475441b7836e02140418a5a836f30bc0408ab0820b041404694ee81b70ca4139848701b636e40db875b1a8506de0b38db509aa32742558443092d059e1558bd881b709cc25f832904e6285421480db090e137408882b3095607bc5638db916ae366c1e285ad014606dc3df87bd0f821e3c3d388c309da19ec3a6871b0dfe34549468bd919ae03ac0b344ed8da219b4620808101a5137613984d68853073c2148d4281b709cc26e8b57193a36e474c87bf0f1e02846cd80db1add1376194848704e607bc26bcdb50eae36e2243c273090e12fe6a1875b1b71121e1398d87142a0ca425f8b57090e2b1c6dc80830852366c106c4990146083226ac29d17b1121e1948273142a10a4243829507560fac1e38044897f0ca41398a150852121c14a83cb07d60ea424bcc4105462f62243c2731b0e121c5ab8497193a36e425f8ac70106366c268c49901460f9225fc32926764f940aa44979b723a643df878326aa366a243c2731b0e0ca40818ac70b12020c6e1809f1b72121c62083a10325121e1e5827329da1d5c6da4045808a36e2214c1c7037e2b1c0818b5686f7020c1fa42738ece080a12fc7412615018644c8061103d080e101874f142d080e194837b046610841d281c704e60fc40f784ab04be0acc10183f308f6382c3d687b125221fec214874f251a367466c84871cc603ac1a8940684070acc0e383a90cda08bc10186d504b601e4048873f28ee0fcc3d6928d252210a2243c74f0dd23362221c2b3075219b411786d10daa096c344927a84bf09cc19483f103de10840e383a50b16097c1f9847b089a382c04087ad2522110a23dc74f1885097e25581ef038e0ea415a866d0da21b5431183f30d2a0fbc32c844f04be13e43dd445d997a35c2227c573193e1bd46ce4273884a0fc4194842104e6071c74f80830f661e3c22783f30e9e3674051849901a9113e0e38e9f0f6620fc04182b3079216c4a74812329da50341f6809b074e0cec22780eb1eba17ac08d851d2739113e6658e5917f909ce13984258e9e3622139c1c71d3e020c3d69291109209cc227842488b33a7c3d987e907ee1132227c3a50b16110c226c74f193d110e0e380a10b762f6c14e819284e7071c74f87ad1092020c0c285b10796370ca7494ed01363734743800900e639bc13986f31eba03ac6658cd926aa314a214c42927b206dc68244299a2e4bec6ce4425960a2d649aa8b4488431d3c5644409a50203521fbc299045a19a21fad2830e7d0dee194859106f608cc99d93bb00f203a41f8811107ea) (ReplayFast.packedGroup 6 0xc5471e867b0e96196c2f6800329a604822b6c08702220f1434983a1098e107e3a78a0c815b167c95d83f5010e04442b64087810e26ec4e5822d053202b44c88a05083e1fbc13c89fe883f1e447058a02815b040c4ff89a3014e2812043c41f0d461a6c0568689010d1a9610f89b6810f1a4c35383a10b1208b414c80870cbe26ac6e1809f032502b60d085ad015a16b435286a78e9e2752352d2510f761e443f28b6b07ee2662351c41f02061a8c4ce899f04022692351c103083e16b435180ad937226f424c80ac8d471d3c34fc9d50402283220fc6a303421a7c99d8a0f046201e420f89c713ae12642d583b30532102a316c989131618b44cc46a38d421a7e4e389d71336288c1d0865f0d3d1a8608189ac883f068499d83ab141e08c403c83eb13ae12642d58295083d1a7e1168299010d1a763a789aa8d371d3c4e246938e9e266233ac6fd142919ce4e38a2313be266c36e8a1289cf1634273459f8b3e23122b6ca231336283c5b593931cb1108e2b684228b3f1d9c2cf462d83fe264a2cfc75b144515ee74c934907ed15b62b685778c5a4e0c14643f5943215ec339857707ea19d42bd87631386197c042859f13521a4c2c883ab1d52405c0518a0a8d27026c7c08689810a020c4c443f587ea15ec339c76314010fd632783f502064f944d48a2113a63a643df878326aa282a1fac57b0c9e0ea44cb80830ce626a41e58dc3013e0fac14a83f5094227e2339c64f0af6265c74f87ad25224f944e986f51415193e3b1857a8b3f040ca2d457b94461d5c50f45778aee1d9c3b189ee8aef287c3b789f08383070421c44a38102300221cc759087107060e08496892b339c20d8ce488eb0a5ca29431f852e50ba18dc1e3049707ec87b41c1838205942bd8657063e149c2cd84bd03a2128c1258dfe838307042bd81650b6a08f415a8045263a166c29381d1094616f443f888110021e443ac864f0aee4a3433941c182ca167c13a876506361a2429381c10af612542de847510fd194e3ac86528d131d646d24475a522522a1b3c36704ad05661d6822f08ea05621c3c38706f20c0a16ec37105b919ce12b8e9f06ce0da43398d208aef3a7c2bb46618e022c8a0b2c7590872128c24b81650c25118625686d282cb06dc0e8868902ca1a4c3ac80ab05664c74147857b0c9e2dac3d98791107e2204330857b0aaa1674230865f1b491a4e055865680930d441cd80488d13184c0e882750156195c25185a10af612f46ff878f11061982341c2a30979195e3ac86568cd7021452a41878002061a0b2c61303a20592334c7590c9d05960b286658eca1d6465446618a6e16f20b2c759087206dc3ac82490156184c32b827509460a6404283cb0b66198432792f500a606cc19d821902460592330c08509462dac3d9878f1ace12f2124c7590156199432b41a9824a0d240d4408796d6021c124465d8b3a16f232cc7651a41195e3b28c4c8ca71d94671464f8eca2b42056c9bd015a2672322c3c30e7652e2321c085144d189e3358e908c471d946d2462193fa100c509461b810602145294619941e275c37a89ac8c2f2aec5398685159d129e580867d1619044e0e2811287cf0f9c2534189873a0622301c1c31ded17ce05580448b2b071430b41db87a2076a263c1bb264901de03b801a85f30e840bf82c305f1129e2538c71054e2f9a253c2a1053230521f3c2ad053e0a945f94187845e061a119c02f04650c8e616926c846700b426392a6840b07ec88a40ab836e4f942f980ab036e0ea4119806917f24424102866d07da16541f342058ca6081419184a7053a53822c9c593081e13922f9c1b7056a125a253c49f094e1d946d144978eda1d643b28dc0815706dc1d482330b6a02ac1f583cb0172125c25690110eb208c225fc5370c0512f63ac876517c512c625e8516815706dc11985b5056a02ac25884bf17f202e42f99010815706dc15a84bf0b6a12c411980ab202209b42f9c24d0eba08c221cc7651b250f9e1d485f308710db61b683a91cba0f9a309c7650eb2288a307d2c70c564e12301c759141d1086501874f140908663ac8420840b1d943b68ca4830f081410c8187072508661658207043117fe3758b508bfb029456e45f78bfa51ca00bd201002e488a2f9c02f06be11fc0fa85bb8baa4b422cacddf29aa097225ec4bd0e0d15de6c9862f19c515ce018802d09c9052e02680512559007e0a5801e8a9302842a442318ae602841184573969a02945864557a222155c10d94208aaf44141099116842b0854110821323a9085691282152385153e117942300c600bca08439187224574266913a8a93028c6484539814a2d0a089c5a102261822118c0a31925079e11881e68a674b543a4452b8a6614ac59345338146029457d452f855a0a7c1548b868a570284635452383d20972130c1e9154a098228cd1d3061e488a288c0a10146322203ac0750895140664880a3161513ee9b68cb50dce32c2276c349172913562ad90c288ef263c23b44bf894e127c2518d8087730ee41e191bc892f129424f84a31aa111362f0844b0db51096044813b828a04ea046c08901191086297853714250fc611782b104b10bae1a39388827704ec00d423384660baa191c7650eda2d7a175c1c504eb1d643b28b62846706dc1e58bf903a253b41198a210ed2288a119c7530eba)) (q (ReplayFast.packedGroup 6 0x1c04678405ba5fe016c02b81ae82b7056c0d844bb8e721bb48d14137826e2982253c551094e2c221dcc3b918ea0eec678444385860cf425d412d858604b20dec1bd0885099e1ad826689770ef425d436b8b460daa2b5c5ab0ae1151e1dd8546811f0eac04740ab859e02aa0e0c157038107c63bb81f118fa1bdc2b545a18b2e33da253c551094d08fe3358a8683cb0794a65823f1f3d07968d681e5240916561a781e305462de22bec6050de115e60518d368ad308b414b82c885bb0b741214317962e078c57242c985860cf43e8413982720b22148c2c306824fd209bca8303c6294207fc0ef01fe05f209ac445052104b619e813481cf1bac9344021862e008409b812d02b500861e880ef036603ec010856301cd11f61ae847d0669144e37e8701152108e61618341047112fe37e866083b726cc0ed802f0609110e2218e3489631b9c54b44a38c8626bc5774487a5d23c1221cc3a728d50a6e04184a284931bf45d1421f854a2dca0b2c6fd0ad1037616780dd036e0e9ca06849682a312c42894115825643ba06ec613036e0e9c06e80ab0cca059413a84ef02a2049c05c80a11fed02ae02280ab0cca05941248274815716740e281150b3a199421c80ab2352168433484870cad045608a859c84331d6432c4115838a199410c80ab043e17942bf85b7022a195a10fc0ab0b72195c25f8631022b165408a8668843302ac10c85e50afa15e414d8c3d043e36ba2f2c5a124a24a4443f82110b3d176614c936a8b3b059413a45518aa21a143408b608aa315445a6421f87861a1410f45518cfe2d222a3c22d052e5052089c4a502250a6e2be85791b2905960b2866481b70a6c06d45278bba51ba28cc701241905960b2865286db1b9c53e412982520d668ad90288617013c987421f853208b42ce80a5093e4dac3fa87f30aa2211410841858dfa0c2a0b2c18502c9081628c90ea830b4f440db4165830a06dc30987590cd20e9c2da8dcb02ca4bd41ac82190a8e12f402c865903a208120b2c165011f165c8ce808f033906162cf85d90eb2184c31881cd0afe125c05281850b6a08f432b83cb0be60ad43368527097a4a341b682110cb208ac43f87ed043d17660e086128b3f1d6431144298e12000c62d8701085115a62278701181109ae6d286811b8109a601593668423127c32e41a58302049410881a504d609a4a0c447985860eeca4b8478871b0b0c1dd838c8a0b31f49a386cc8a070d3c81044bb82564de49ef449b8272523222fc2c303f63844095937888430ddc41740e786ee039a1b9caf306e62c521fdc2c307a90be61cd822d05f10fe611683f58dfa0d1200ac37700290b2616480ff09750f563b9880305d50f3e2988d22846f0e6c3fc82370ee50d8e6518d1b03f62f7a032c363079e1c240328d1a879f1c24990800284ef09dc460437383c62b821b5c49b0bb108e61fd8787047102b61a580ac86d30da49f943158a064c7c9ef42fd85861cec94a83730e9620149c442f98d0a1a2a170c1e31739098e1e7947c84730e74170420d873a4e7c375946682374e7c9f683fa82171eec9ef40fd81fa042c00d40df896a14841fc40ad86a62e42043c0872576167c21080ad02060dac241809b01be4e540a7820d0e9e1cec3448a0d133227a44e28a110b120efc34f82b3281a0e9c08d89dd01e24e7c17c8f5f0f6608e486c420d8206120c9ca89c70ce6283c51181ff074e50344eb40ad884202b4282874f0ad102b606f820d272a16bc99d8111044e01e428e8395015a1d3c5068a11062a2752056d3bb01d24cec03c8a0f14261884056884110b6098c3738a22841b08344f987570a0a08362c880df040716bc25785c881bf10841b583d501be080c1068dc30906027c3a78a0f138e27f4222866f26b63962106c2fd0a0a1d3c06fc45f0b1a0fd42d88dc329d2171c04f8123008a28344fd851d01be106c1068a2287eb15a417ec2fd0e9e0bf4081836b02221794a7683c707e9179617e836b02221a7c4e242fd86d6117c08881030172372c02286a10462283c4eb89df03020f04511873903fe0e7c4e382b529da0fb41e3833b02a227ac09582c305fa4f7a22fc42106d617b43a785e50a0a120c22f868907aa080c316817f0c32281c4e781ff137d18662c38739096a283c22284990b464b6432f89c68bcb0f54101874f020604443508a0f0462275c50981810b4e11140ff84b50bca271c3dd94ed27be0f1c4f545ed8bda288c0228a11133215a4a74812302fe160425a85a50e7619d4a0188630fb2111450645ed86d6044408180451446284450689d50bf226aa2b6c67d251d15a64d581bb13310dae327836b144114164cd81bb1359117ea058672883f1cec37e84b5101a1d321faca0d142a26ac4ea860d13d10dae3a78a1e862b02b49ad9354841b2a1428241ab8b462902056c581088a124c22f408787ea4aec2cf808727ca02b42104121874a131a056c2b5090602b40d5869d0e9e04820d5c483135a0ad4090899b034215a43d692910c31048650685ab1332275492880a10f761efc3c887f104ae18bc1b589dd251a1a944f440ada676040c03c94ed076602b434e820d083d02b699d807902061a8411881ab141d021e21080870d36271a043c59f25760fd404381110d12026c056856d0d261a746e1809f0e9e0acc5b587b3107e0e842c48a0d0b52) (ReplayFast.packedGroup 6 0xbca108c59127c20ec4979927f0eb60b3c33c84ef0e1234846d7834b0e021484375927302f248ea0c3c0db02560a7c045810327c201fc0c382bb0d221d6c27787091a4209ac28c4187a51612ba095c0db0116040c9f081b10772353c2d28d37014a1a143a688c10fe21e0c2ec8405182e4a2c69640db81564f6c055808b059e13bc0de8d471b7e0eac5fd848325ea4c7499486fd26be0f0c33c8c450676054c14a8d19073608b479c82fd17b9022e06d876701160eac99480b917f6036c16784ef0cf21c2409582db16a614e437486fd20fd04ae095808b09de0eac10893290e122fec16780db0cf202e49dd933b05b614440c386e909de41fc13885cb20de12ac278942925fe417a138c17904e1061e045821102564eec15a818685b7036c0458bfb025608441d582cf0cf24eec99d8187056a0b6c2e584ab28524f2216dc6ed09de4ca438480b902f2050c83f82718e3a41320c3c17507d9050e3a782308117036c045874f1661022e095821101b60b3c0c382e1017214ac045827105ed022e2a18591021212ac2e185630b261dac16d808b0de206c42ee9069000641c4213839508664182045c7a1033604e40458143009e1082170c0db05c20bde3a78c7485c3084409580db030e0b3c27d8679014209c425580b92032419c1ca849d05a71d3c69c42718e9e34bc60c81ff1a71061e06d92f3030e1d3c6a0418781b604ac3a7812d8b0612d42c883b124fe03a494585a7030234bc29084bb088a34e2095c211047a02ac06d93e301562fec16780db0cf24d7c13884ef258a061c095870900ca0864096418781563254a1e8d0c825709d4055812b062a318a095c3ab059e13bc38482192942061c8db812b026302ac09842758156028c0508c8c84e302ac5fd84ef056a4d7c33c842b0e12019410c920f025b0314065907f025a3fca10cc0ab28c504ae1e08181073e1ce409582c30e064f7c94787bb0f7e1ef43b987f1100a09c418e42118422036c13a874f194d084606d821104ea4e1a108c2110432036a13ac76301b508665fd876304321d3c6d6421981420eac18a93290b89084606d81b78ec61d3c6a6412d80964d5a06dc0db025a05ae3ad8ca8825b036c1cb834b0eb62d8c085c29f076a070c7418e3481b708641d58bfb01b6325c585854926520c5463240db8422086406d83ab021602e4994816b16422d2c342812c82d70eac99483c30e7606042a4816b036e183416193df293630ea0dbcd0904ea301a0b5c3ab26524eec5fd84ef25160ad438483ed02d606dc6818d090bf2343a085c0ab07562d6c050818105a631149948d190c8a042a169c0ab17f636a415a842b062a34620dbc12b0e064012098c2e11809036e10c83ab04220bdc108821902624a2c1d5932901721a4416980db16be2bd40db8b211c461a6206dc2d3078615249478d09180e347406d87f319f6210c1b5413184320eac108813105ef3294585932918ca15242b68c908263084410c83ab02622d7c33f9329164204b60968ae48263084410c8bfb07560284994813105a64a3c68185f91a110b4e33f86851b4504c66d581311a1d0866108821925162cbc6398c1701420a6411683f51a6d08661088b2f18e634b410c92f3182e080469b42758dfa0a6412fc22d068908666968d3f0b020bdc69b42119a9e0eac5fd932916c632a46d781c91a41074668c81c981420c520e2c0ab1b4106f60558dba830f02ac5ae8ca306c62f7c68d80a1088505660558d32821b0d7c9fe4025845e0eb40ac802504b103fe08680fe81e70ac411783cd04be1794103818701e6096a0dbc0d91615037628080d9814a02845a540ab836e125c06c81c90156502c2ce40ab815607240e280dd06be4ff432b40ab83920e9c0e280dd06be51ac33280ab046a06f433481cd86be0e9c16941c98ca6036624b81b701b2074430980d903920eac99481c502220b3c13a866504322fe424180450e12528432b84bd00b216da0e4c0d9039a19a206cc5b5047a036408881c9036e4f9406c41c98b6a08f418d84070cd2184c2cf81c90f2222042bf85370421101e334804517f2195c13a859f093e028c3418406863719a42bf865714f21e4444084a52869036606c81b6838311d43d941138a26137206cc66501b2070430982cf08be0eac089848329424ca425e86570432016418d445f8226120c06c8ab5097a19a432b829d03c60e74a2a8a78822703640e084bd04ea184c30480a10f761efc3c887f10226195c66185470cd24b1410c411387520ad42f9910908be086206cc11301b21992089d28b022503660898551263a4b8c14a80790cae12f42cf839b03c60c7c3c280d88aa31544089459b814e2f322a8c657097a09d41cd81e30aa218220cfc6f726e6067a2a8c7bb0fca282418f45258f363a020e4c57f14f207242a844a58b36129429285bc822719a4332811304ea19a424186570c62167a089c57f0c121eec3c88a790cae17cc2bf94350a4a044a30cd069200213f482c45398a722c0a2f6c2a1054e0aac5b2429ba0ca0884823423f853608fa2f2c2b125a50dbe19e836e83331bdc9b981988b730b0c11681e303f60cf474294248ad30e6c2b44245852e09122dbc1e303f61c048bc424583c608b439c83bb05860cf412287452849117e19e845e8ae33f540c690b68aa3271c3a989c488bf0f0422f41b18dfa))) (q (q (ReplayFast.packedGroup 6 0x2ac50d445381563012224c0ab1889110e0558af2885702ac61b4425815630c2210c0ab1369101e0558b90880b02ac5b843f581562b821f3c0ab17b90f3e0558a5c877302ac54c43b581562b321d8c0ab15650dce0558a7e86e302ac5ef436b8156292a1b4c0ab178d0d2e0558bbc868b02ac6cf432781562ae2191c0ab14e10c760558b46863702ac666431581562d6a17ec0ab1ae50be60558d4885ef02ac5ae42f381563632170c0ab19450b6e0558c46857702ac6ba427b81563552138c0ab198109ae0558c22849f093c670418f8742063a127c74f19bd091e548874f151d089e51a81cb1661088e3ad87f68423025c9e441e783ce28dc0428a4283cf02043e440f986ea03e20eec0ab16ba06ec56641d1815652020e4c0ab180a1c0c61f405f80be123400141b78156362c6cf8dbf040232820cdc4fb038605b60b68b130dce2c5a0b6c6e90bfd05ae0b5816c833316440c3c05502f327d4022416d864630b4918872324f105ae3708717185a49bc3979232828b02ac1e78d3a806f119c01b413581563b22096c0ab06e5041605581dc815b02ac056407f815602b4659834f1759006e07393e500aa011403f801a81f703ec5e986e9171d03ee37386eb1725006e073928b003606f415a842b0b760bc430784608037039c0828055008a2fe409a812d01f6006c09a8055008a05140288516826b039c082806300aa01141d8814502ee014493f855b08a5006e00d80b903cd04b627c83b124fe065c21284d4822302ac6508dbf1b3e4b7c13d40e780aa011411e807f8a8216bc113405580fe0154224807f0c7a08f203fc05501ce044403f812d0e9e1d8c670412d99be1d5c67140e780fe038403f80e681c31d9c07040e781ce32d2084c5b1044502260b4832e80ff05ac02a84ef00fe040c08883ab17f60f249dd932907d219e438481790c96042437e87010111042600183950a5249cc079c72524dd02262e287631a4101fe0b5859101e602240b5805500fe16c41e881b302e2093a03fc07f0e9e1d6c0c3407f82121d9c690807f16c504265988cf11a8234e405183148127066c3b381b6811305ac02a80890ece1ba43a780930a864bcc3d085cb183201e40b68491095634e409a8d2e812702243a786e90ece05ac9f085910cf23504598812d0a4230645d98199069e024a044c16b0b220224079c1090a861e842e585c70ac613942f7876a811301540b593e10b2219e40cd80f30eb634fc59784fb1a6e14840c083c517620d3c0448c170332024e0f1918d02f646ba044c5a501260224696867b0b02111420f40f3a7c2353c0798b628337066c3ab875b1a95066e6a7876f1b8103ce1a5867903861d6c6d786eb0a4244cc0bd915c8113060c1d8846d011203ca0c3ccef165e0d04161857927e905b61e693e10b2204242a192f303361e841bc85c70ac613943b5860b0de24b2c15f891682d7015409ec23d022206f2095d1dd204904361cf85870cbe4dbc1b88532821702ac6df407f83860ce202ac05500fe18f406d8c570e9e315206dc07f00aa036c0868bfb020618f4962874f0215043602a807f01b64b145fd81030c7a2c5c65681c919a5042e58c8cd5039232ba06dc0db0ece036c03f80550c7a039e3a78cb681b701fc31e805501b603863ad8ce281b718f465a407f80fe022e0558e8a80ff015403f808b047a0f2ca1680c3815651fa045c0ab00aa01fc06d84ef27360864384823d0116041c1af80c31a32436c1938bdc811702ac66e85a5199a029404540db81562fa4951809f0ab216649528cdd199a1bf41e1808b8d0a1d3446087f10f0617649aa94a717fd01fe055805501c201fc5fd808b1b7604340e6408b8156039c668407f80fe036c3b3808a80ff02ac03f81d116b50386962823c81b702ac095807f815601fc5fd8da880ff038403f80ab01b501fe0558cab162a440403f870106d2042a095c12b075e04f412381c303362d3a09ec0ab1de504ae0558e3681cf02ac65581c9162903860558d4681b7015c0e18b5a811702ac59581c919d901fe05594b680af02ac123405580aa015c073808b020604f40848c990eb631b202ac05501b61bb4262805701ce1644045810327c216c416784ef0cf210a409e8211049e01fc0b68179231206cc1ba8ea909560f9c09583db23d9015626280e70b22022c08193e10b62036c16783b100aa038202bc16b09de022c07393e10206015c16787090362061c09e81090cf213ec6a08ce9182234c479c82f8830f022c07393e1020613bc06d81b10e12015c2c885b1059e13143768679027a0844907818707cd08462c881030b620aec0c3c24f02da46240d9837500fe12ac754413d8b2216c4453850724fd015e04580db01ce164408193e10b620b3c1d880e125e6015627c927f002204f40ad805500ae1d9c27787090cf213ec0d891e121ea498c279927302f21254187923a82d71d9c06d40e78156036c04582cf09de08f497a8bfb02a60d7433c935f043201648f0874f06c5036e04580e70206036c0b58c72825731d43ab8c7081cf02ac65080db8116036c9f085b10256061c10884ab0b86150c3ad82cf0cf213bc3848d211b4a35ec6d78701093a039a108c12b0eb6022c06d812b04220ed41cb93e109de1c242d88c4d1a42364c380822d058636942d184450a120b3c33c8daf096a1bac2c08f391e76) (ReplayFast.packedGroup 6 0x9661e182770e99082624b824e83fb4b5c4fa41f78ada07ec19141f583ea12541cc837283eb0e5c1ce83b8826304c42a84111825217bc08b8dd10222141c2b6856906e5044611681bb0742139426e824325b61f8a030c6f9043205042d981730a2d00e613a8599014a0c7201ac57f03760c52013c3e70a42009c22f81bd047a00d41af84390216164c37f829d022100d60de802708be08f401c82b50752006c10483c9045e09640de802708be08f4246852102161bfc01c801b041208d42bf82b5045e0b0c1f3834705120f241ce817f077e0ba42cf82eb03ee00d40fa85e70ba216ec76280050cf60d142d4874d117a22fc3fc8773100a0b7c32883190dca198c0fe806085d751ec17a4289845e0f241d482b503c209661f880ad012e52c49614209891a00e400d857f073a05fc11e83a9056a148408586ff077e0ba416183e70b2616dc14e82eb07aa200c403822b0f221f8410681e1015a09642c3809704ae08240dd944723820c545fc8152841b0d1c11240398a42123408586ff077e0ba4161823d07ce11241cd81e30072164c116828907aa02040c0857f00160c5201cc3e7091a11240f182a3021608f429082b306ca0fcc01c857f07562feca5086790be6460a01cc3e7091a11240f182a30dfe0b0c1a38081041a144429f803922fe46048c287270d56460a1b2c3e7091a11240f182a30a42042c37f84ef00aa1c242bf918501021bdc7dc428985d60c7c3f48806826b03e41444105826a041211bc3af076210920ecc5b303b1009e11e861b037a0c5429081570c5a1234005857f02fe120c224810b004e164c3178344804f120c31881570c5a0acc290810b077e0ba4224848d067e0b0c005857f01d605fc1e5815700ca1bfc2d981b306ca048c11b80268c63055c00583548c5f16a41df86850c8a22f49ee462d80160d5402b418996360622311c4430016075a310c4dd00160dca042c3b1010a002c27c461b821614840df80570cee1232055c0ab21050d96075808121060d947b941c58e9e0712309c2b125dd183e4c692a303a5182690591dc8aef15dc213444f82ca113a2e2c6eb15810a1e2ea82868acb149c4d944978dd21bac6d54421892e0d441a78420892f101c1ab84968abb13741fa834d0b6914d63a784608a671d3c5a9451b8a4e4dd227bc74f076913b622481958e9e0b6a07bc39b01ee06521d8c08501020ec2046c2350119138611a83af01022a8225dc5351ad511b6696874f1a5d0fbe54486ff15850f8e1118d2480fb01f42e343cf84e21ba417e43af810602140eb4073853201ca1aac57f038e117a174c73b0e72042a170c56d038e11b216ec3b5038e1182163c4c907c50b166958083152d0a3e1aa84ec850b473c8ed84fd21b90a0e27884f321e109ce1ba931684db000c1f782498e020922133c55d0ac906ae0d584e083b74f046c741b18cfe1a046854185830a06c46a241d794be1d3c530419d855e0acc0ce8c490e9e312a0cec7570ec631320cbc1030115053627281bb0ad905261b981bb09b904a622181bb079d045e09681bb079e078c1b9410786d6002c1fa4103856606f2080c58b0a6503f61b581bb07e903de3d987b10fd21fec16e40e5875652845fd86790be6442a05bd32906ba0ddc13140aba8ca045a047c61b010229aa046c28f01022ada019c1bf15cd00361c5800105fd002e08180b7001a002c136809f011e053c1e58103075606f41f5940d052a0bcc28c82db02160b8405583bb045a50ec1fb400d80660032039c29d0809014e016802b29dd00ce132800b04da0f2c2d981b300a62fe41d5818324163a1c86f8073032e06747d8855f05d20fa2006c03302061d3c2c9400b808a0154006808d1cde0394005803307963a1c2ac92e102524672046c3cb00660232072c103016f120c0de403380664c72005c00d008a01541e583ab0016206c8148273036500ce1598032801b011402a83ab27ce00341e5808d836615641ac92e08067040c0de400d808a01541e583ab0306053400694590ab2159c970919d0066075c038839301ca0fa2006c149029a13dc00694ef011a4dda006c14d016e011402a83ab001a06742af80f70c12040207bc02d1f6102b61d482b525ed01fe38e8002803f007c056801f07b6015a00fc5c5067612ec03f87d500ae0d1c29b82c501ee074c02a8107075e4e0440492f3254a011400f88b90ab615640a3808d00a2146a07bc2c504c603dc09f92a317d2053c493936104ce158c05782850c660a0c16380fd03b517160ab85c48c1301cc4e045ffa99e4dd229dc37728810f8e21e83e310de14ea2fcd15709e645221b1c10301cd02ae0558362810f02ac043445981561162032c0ab00c907e605581f88be702ac9af43b781560eda2f7c0ab2955179605594988bb302ac5c245c5815643522dec0ab273516de05592de8b6b02ac4d3459f815625f22cec0ab17e116660558b068b2702ac65045878156362a2bfc0ab159515e60558d7e8a7702ac29d456d81562a322a8c0ab195514e60558d008a6f02ac67645218156346228cc0ab1a35144e0558d648a2302ac6d44509815635b2283c0ab146113e60558b3e89cb02ac58f44dd81562c5225ec0ab165512ee05589ec894b02ac5ff449f8156332224bc0ab13b512560558cb2891b02ac66d447581563372236c0ab13cd11860558a1c88bf)) (q (ReplayFast.packedGroup 6 0x486034819704ca006c15c805300c60eac0d080b90d9650a4234927f02ee05d491340bb88a610141b784a48087065c132806900360ae41d3835f04ca068405c83c103021a5c00d8057037611ac1f48e67004e0ba41bf938126b20c6407e814d0ffa08b42a383a303ee1fbc819830d1ff5008e1f180690086008c05d93950a822fe41ca812106ca04941af81631c62000c37f83be82c7192c43b412581762fe41ca80430a824e54011867909964574398864b22c504861e3835d2652051c487837729a20cba05dc023039e50cc9e74023817604940118121072a0f2c241942d17ed008e5fc80228243049405d817307aa2fda011c04300460e5c4fa858f02422fdc6628cbb29da0e941d982ba8243010c4fa858f00460e5ca16835f07660fb415a8aed184e306c0908c1c824b02ec02182cf024a0e540b193950a822a8c33c915d0e361cd439880032266458c1ae8625297e19220b1c0bb024a0e540218023072e058c0b98aed1842307c19c854306ca172c1ae8c1d092212ac1f68c270146306c14a837a82e7080ca76416380460e5c23d80df06ca120461041258086008c1cb8bf909064f845b48c2106ca08e460f40bb8086008c1cb817f046a02ec1598125059e058c1ca8bf903de4f84a748b69008a138404d836502462a8c33c823906821c046fb847918f5058e09280bb05660a540218023072e05cc0c88bbb02c6037c5b48bb88323008c1cb8081024a0d3c0f18043017605cc1678235293e0d74191416380460e5c5be8adb177602041e080a10b4e037c2058bb90922509a092c0bb05660a540218125072a058c0b9c235004616bc2a085c30b96138404d86cb28b9058e1ca83d5072a008c1cb8c4f162232fc04093271c69049602183cb03de2da4a168cc51972132ca308c4e8177008c1cb83a100860fb41ae835f06ca02ec092826f064504960218023072e16bc2a08bf90b862c4465c8cbb02030ef426340bb80860fb41ae836506be0cec011839707420b0c05d81e3024a0e5423d83230b5e4e542a085c31ad2132c6a9865f0201049602183ed06be08d401183cb03de16c45b48679099605cc2e584e1013600742828f9a81770d741b2804300460e5c05d8bb908f608e41ca8bf9177502ee2c6854316d24e541898adb06722eea021c023072e010c092839500ae07e404082fd1c161ecc3d887e90ff60f3c05d41258086008c1cb8081037a0f2ca168271074205fc17e8739024a065c116834b03c60c7c3f1819125b60d92092c3cb285a09c417e83cf024a09ec5fc850900460e5c02180810236144c00d83ed06ba07c41a583650546078c38091850a16460a092c04300460e5c0408dcf116622d43fd87e9017716541a54043803609aa011c3e3075602ec994941b07c6002c0928b39024a35ec1f180bb078e50dc9dd80e900160e541d583c500460114a6094ba804735eca1b80230b2e010c3ab8d76824b50dc0118597024a010c3a783be824b1d3c0e740bb87c6002c9ff802307c650dc0058395064616bc2e7853d0a8214741b293bb01d20ef405d8d7b13fa35ac3738583069204940d481630aa6513c3d240bb86ca0ef401183e3286e002c1ca83230b5e173c2a0851d277603a42d681a9282d008e011839500160f8a011c3e3286e0eac005933b00f2008ca0680bb052a0ad41ce822318ee320c2688c788447008c05d82b50446356c6bd8c2903fe358a111c00b0756008ca0680bb056a0e7414a8223014e199a111cd511ac215ec60e40bb80164ffc05d83ab286e0fac1e3836507664eec07485910446073c6b189f5272a16ac04384bb0351088e111874f1ab1088e11184450c1a1a142b59401008902ee01183ab281a320c3a78c808047002ca1b83ab0b22008c59b83b5078608d475480bb279631fa1e1c023184a0f0c9f28c7e8787008c0058b371aae35e474c87bf0f064d546af43b58046002c59b8d57286e35e499d8079052a13446af4203878e0c8a011c0230eae1a5c2c88203039d0aee58884c7197109de3b3876f004d03ce13b87270e2203ca13bc27724f21c6c93642778e321cc493942238e9e35820e7c223039e0e5c6b883b513fa14b41e183f3198e03ac1a882771676049c2f58d7a84ef0ed44fe83f3198e0d440e7839701d635c429683c3057653a413b8d7a87e70f0c1eac46b06450f0e1da89fd039e071c1cb43b584460f0c1ca83b487870aec00583cb072e35ec1df94ed03de30a45b4942d1ab635ac36e8cc6877f507c6bc43b5839e0e5c6b88323057635ec1e3835d27c22cec9f483ed29da0acc61486111905088e6bd87671a4d073e6b8805513fa073c1118322839f0e540e7800b1a4d088e1118d27258a01a21d8cb03037629b21cecb3515fa2ccc59d820115d90e5e1cb8aaa873313cc8a643978e9e2ab21b2ccfb0e9e33f2191c7090006117437e870119f90c66094801b0b9902b61f3834f0919006e0de801b07520ad48848483015a08ac0ee40ad89060ea415a91090159062602b80ad045606f423a83b50a321a5c013858b0dd208f40c4846105eb2fe403242eb8046009a056c0ad04560ed2056c0ad05bf08ac17b40ad815a0a2628c822b8e9e1d5c01340ad8bca17bc02b81bd0d2e009c39c83a50e9e030c11e82c30dd2071473184c70f760bcc3c887f90ee6382ca07822b05b607840564277824617aa13ac62520ed) (ReplayFast.packedGroup 6 0x6ec092432d8396045a191d0b3031a3f3218cc2f9248e0c340908313822e070c515430d952e070c51742f985f20aec51742f98576070c54b42f181ce014c0fe42cda6fe3f2a150c12121ca4ad42eb41fd83fa07c40dd8277838628fa0fec1f103f9011e00c817b02ea16349dc80190b1a02640bd817500624edc02341fd95b2072c51241f589ea3da20e9c0310826011e2c68046835309ec1379244830705ec2e5801882b316bc0ac938f03f905660bd816f003213544fa414f838606ec0fc82ab147d051659381cb145904c60f8819115c504960e58b28821b47cc8fc826b2405040e8f8828323dd026600c817b0b9612ac0494053803205bc8c4805323b901be03781a905422dea037c1a9175d014e0b780190b6206cc1e8920b2311010e2fc90cc80330064021835d0659010e00c835b06ba039c029814f03a607d40bd8175067607c495a804300de206494880990ece0c5204cc6030ece0d12021c4bd02b2028c809901500860512037c2a9076e0f7a029c01906ba0114073816f02f605d414780530faa0ee40f882f90dfa026430781d30ac62fa48bd815922fa01bc0b185708133455c0018071850e0bc2029c75b0ece042a021c51b09d212dc8d087d6803308f4186801b00320a8c0928195004d00661af801b0f3605ec0988019008643e48bf809500361e6c7c480bf203e0a3c8ee804517f252b2021c35f00361e6c0988019021a0c340ba8103032e399c0fd909121ee02547c380bf031a010a00cc35f003605d40c183ab29de014c5fd919d00aa3fe433c85f30ab615642af8045003202648c18515059a01c41f08392826306f434b8027003606540de8697004e0d7c18681e30185043613b830d0a6e006c1af845302621e6c15181bd02f60c4c1af85510036114c0b7817506761a5c01386e9021a14e47fc856d029a02045fc801f06b2054c10c8f9c86270d7c881871b0e4e1cc4001910b0d564412186c17305d5008e220802285fb18fc01142f5887a008a170c4a100450b062498022857714c401142978876008a147c52900450a2e28f8022850710dc011427b886a008a138c433004509be218802284d710bc0114269885a008a132c43f004507c6320802283a307c40e840db84ca036a006c37d0019098e3009334834b0eec0d242458b4a107a120c3cd08f908fe0b884c084731d6c3b38d92846b1d6c111c7671b49080e2478555091507e654d81bb1659045e59281bb152503f608b80fc83e30a0c87684fd24dd017e02f828a83b3021c2a184c283a343a492a84f524bd073e0e785fd15a9073e05080a3170101f62d7807c839b1274011408d875e023206cc0cd0c7a026c1af83a7281a0fb4994903d00460a5406c808f039a073c118874f0a01073e0e781d115aa0d1c57c41d18942074406b878b0f220d1c5f28a6503761624a6e41d194722e2c0dd83e4839f02e47a441cd95fe29ac5bf8c5d03760d1c7ba408f811e0ebc5f540d9819a0e9c1af83e906fe40f4994940d0c7a399c0e781d1039a050c06c41d1874e0d7c81e940d0171073604d81cd1e921c747ad41cd847e079c0fd81cc839f1c242dd9395090d073604d8f4520660d1c0f340cd819a073411e40cd847a0d7c0e893d1019a09941af81cf036d074602b92b70251073e02b92b70e9e0772046c08d186906a615481a8835b0a8c1548c0c83530aac14e8c70832318ec01141638836008a092c2a705561012091c2a30891033e0e38057091a071c02b80c280c309e418d4021830a0a94227401f804607bc00f816307a2033c01080610e11033e1e8842300c316cca57806880431a5c013801f07a208f4005802100c2062416e86ff05c10186001874f05b900860bd806108fe01142f481c4803f058c092869707a2033c0c88123004222240f78027003e006c17a80450e1208640e2841b23fe032c1348fdc8247033c0b181228323033c0b183d108462224091c12303de4d2c21040cf82c606a403480cf08462fe411e40cf8322058c09280b1039e018c018802b019e06b20e7c125016247749c6802b09b606a40c884730cda19c4495823c819f11540678fc3086a3ef20d6d1e523ce10b48f141a9832216c444741a1801608f20c8c4ab02c60fb411e41738e9e0dc20b1c1ef02c504961e888a9024a058e159823c824b08f40ec8423024a1a5c6e182f5004e011410c8709038a106c83080c523fd04960ec8697024a370c1598027008a108c10c8709038a152c2f4412587a222a411e412382460d5c1a9834713c1048e14783428243100c0114111844a0c7c3f287dc809311ac090844309ba0fd40968315052e0e6c1e383ab02220c7c3f387fb07d24ca419d85b50dd2043402485a109f104861d5940d0b31044603c92e30109033602b819726960742021c36b0036075c1b981e30736065c11682650f360a542bf873902220f1c994835d06ee098c2f785070782010c03380cd063e1f8c94887ed0f460b040918147035a169c02240438086141a088c36b06e6078c1cd82651cce07dc2b685250489010e0cb826500d2006c15c80430f36068405c86c90d96008c090809502220d7409280fd022e190481541259e82090480a9007201608842024111832e0f040d086c90d2e124414a80270e7204440928a6904821ee2092c1a102920c6407e8569029904467a0811101f9048609092e30959)))) (q (q (q (ReplayFast.packedGroup 6 0x75c0ff8326809300cc04782b50092065c14a819528c207fc374831a809300cc15a82b3036e1122019c0331b860acc304403382ea012401982b5011e00641d7809b0566073c0348f4300da1e6a024c2b500921e6c034806d856a0362024c033056a023c00c83af013605d40248f8b00be01a2024c033056a023c00c83af01360acc7a188a500ce1b0c3658f991f2a08c410d874b1f0e43147ce40478f363dba019c033056a023c00c83af01360acc14a80b9039e011c7a78499148a2b745b68589074206ec0c94047856a026c3658f5300d2011c3998f48806701a40368033056a023c00c83af01360acc0ab804905c2021436585cb0a8605dc0ec80d9076219e40b3408580be023c01982e100320ad41d7804900da026c1598295010a150c0f886350e6a3f8a042c3b104a60484059406d80660ad40478019075e026c159806900da1b2c05c808501423d4c02f82211e91021601982b3011e0ad400c809b075e01a403686cb010a150c9ca804503e20a3c7f1408580660acc04782b50032026c1d7806900da1b2c04240b39f7608847e64085856a023c00c83af013603640f8816d0cf23fb2036c2e10b96150c05c82531e9e3f24050812102b1012615a81e480670ad40478019075e026c15981970066021c15a80cd025a006407e81970142023c1d7809b05665222019c15710a2015c09680b300d9006600c8033032e023c15a8295009212640bc85ab07f901261d58049010e4ca401981970092021c5fd80da809300640198057032e023c14a815700920284042810781a601e4a77935d023902160cb82b50f121e2c94887e51d320b6c1fb810a8093055c00c803300ae065c005818b056a0a543118049010a041c2ae8621025a13941cd81fb0221035e118874f01b900ce0cc82b502a9006600582b3003200cc0cb8199139a06fc5804033875600cc06b808717f6006499480db856a033404782950d2e009c2f994610855035e0198019001606fc18e40338032036c04381bf00162d343a78b4a8033002c04782b50032035c0c38087037e2b4c1008032830f0ad406d840504020dc206bc00b0566065c56a81bf0332021a00cc019032e066404381bf0566002c586874f1615006600582b301720eac04782b501ae021c06d80cd2652029434b802703fe114c25281fb067a399c00c903282f3002c0c5869702f1035e005818b011e0ad434b81bf01ae05e6311804903fe009a06bc0a50016023c24c82b5052a4cec03c80d70f121e2c42487e526aa2bdc1fb8b6282ab055499d408f811e074a053c0eb03c607040c7408f814e15e415a80a7084a033424f839b06d2078c047822d05660a54052817900160eaca5080b909f2381480382c90a720d742814179811e0ad40538425019a127c1cd836903c608b414a8237063e1f8c3f6827905e5029e15980a701ef18246e140a7856a023c06d809b056602e40538b3d094602940e68f4f0d863d5c3428b40814f0ad404780db01360a5405081790b56073405383fd0a8206ec2e581d70d861b2c1168ab70d0a03dc836828320e505e65578c2b01020b9a053c295056a023c05385a7014207340b183fd0376075c1168ab701ef09e434287f31086080a053cab11b1230bc6be81bb014d036e2c880db02f1023e1598197011e29ac078c591030e01a2047c18b011e07b4043408f85660ad45f580810316065c5bf8295011e06ec57f93e116d20f2c62e8c85285a161462881e301e20cf407b41ed838e023c0e9c1d3010d023e15a82b3011e079604d81e500be3dd20f2c7330e3a1ca47bf800328e23e0a0e9c15700d1074606d806882eb0acc05c41598a662d42097c5a30d0a1c0c12c4023952e048454e84b10b06147425a84cf10ae217441d8861096a048428e8a950582168c0b180230e3213fa08ac3a92651017e0bd816f0032056402ec047007e00640b794e906ba05ec0a9805d007e05ec0a9804702de192c8be81d1008901760c881f117ae0a3c098819103e204545cf4047807e0d7c0ba8019277605bc1ae817b0b9612ac0c180470b8e054c2b181d31f2245f42e584ab042253a495a80450cf20172023c03f003205ec0b7818322fa05d49dd85cb09560844a7492b506be0d742c680450cf2011c02ec0f30d5e1b1435f84db071e0a34303825d051e04bc0f28285207e134a023c17b02de00fc00c818302a5010e02e8390808345741cc90ce807f00fc325817b0032172c0238277008645f4018803f02de05ec07a91dd095e420402282f108ce017c2b182bf115a098415e825d0a4651b40f6804084c300c4117829306ea0f3413982610e16010215fc2bf02be17d49968b6716e61d7c5bb42f1807e00640bd85cf095d010e0218277008e05ec8be82a1854245248ab826b227900fe01f804384ee011c0b7817b05e245f4038805e807f09dc8be8047003205bc0bd82f10086017c1508031007e0a1c20a42f184ee0112150c2a105060bd489b42a1a28e09bc89d4277803205bc0bd818393ea156c26a938f04fd0356809900f04d6403204cc0830146126406a87890f164a443c883671cc5014e13b8a24808f026402980e702de05ec0ba81830422011c12982f106320ce418682f90676070c1508116867728a45158a250552048498891f086730cb4092812106720aec8584339831a0aec7e5431986320c8c1968121024b) (ReplayFast.packedGroup 6 0x4142b28240813714ec2b2833280db007c1078064803f032c068820f00da007c0228055016602da00fc06d01a2032c053820f008a015400f82190e1202b404d80b3803608f2053c0b300da0a5405383d1036615642b181af015e02c410792bf04824f1c1439365065605dc0ef8e8e816701b410780d101960f4414a80a70036002c95f80b701660d7407f92ab02f902de09f80b3803e0864384809b015b12b47f040a7847a01b610780cb07a20d8c2d893e1021200840d984830e1201b4048c1850396044a036c02b00d900869f08021003e0094010858f052a16c41e880c6804316c41e881b3041e4f8414a8045012205bc1f6802081230d8c04d85b107a206cc08484ef27c2032c384806d806245f40b88fd31fba09ac7f44025804a039c053402581ce01bc06880cb018a0a5405081bd036a176c10780af0212011403680b3175e2a6c69a82a30b4630541178025075a07ac048825b03b6196c2c48445015a38f2059c20f008a04242ed80af036a034406580c5052a0a9c1558ba9147e2d9c2d1822f004a0eb40f5809104b62e9c32d858907b21114056c83d1092058c244406d814202b41558a3f171a01bc1078045037a06d4065811b00da150c9e4828f0c9606447f140ad80de02841078045037a06d4065824f175e2a6c08d806d0a864f240f8828f0c963f8a053c2ad0552072c52640a1829e028415681cb146502860a781f9011f0aac56c4085824234a2036c06d055a0aa45e8406d9a7a0aac5d540598b5e052a024c32905d5011e9768334806b1ccc91c401980d200d400c8033095607bc2c782b505660a544fa85cb04ce011405c854300da016402480d7008e1d3c5738b4d163207341af94c50bfe0a6a024c033003207bc159804902861522024c2b3003200cc0f784ab0b1e27d415a826700da01642e58543017201140cc8035052a01240dd9011010a4054363826308dd02160e681f1179a48b45b6406d82be279448387fe8093078402483a706be50b41bf944305fd01260eb8a6314f60fe409b4035803200cc25581ef0b1e0ad415982cf297a00d4024806913ea06642e58059017201b42a18679010a06ec0eb86e903c6419c0e68a44810b1ba480c406d8142073c05181e317d9016605c8132809300d400c82b5006612ac16794bd03de0acc07680b9026601243a78af68093078c3a78ae6806b006415a803309560b3ca5e81ef006a012402c8ae515ea26ac1a7831700be43ea02cc2b3003200cc0f780dd0172012415a84ab059e52f414a80ed200e011402c81e31712166c5f1405997ea313461d86fd1bc5012601a8019006607bc15a82b3052a03b402280dd008e06ec148805903a201240eb405998ca29d496289d4809301240e88ad080931bf40e8825f1579011e5858af516c60fe45a5403580320ad401984ab059e52f40f782b3006a06fc0768af501720c5c099403580320ad401984ab059e52f40f782b3006a2bd418b80b901ba401a01ac2cf008e006415a803303de0acc06e803501da011201ac127034e1eec3de87910f4e00d4527852d2839011e0ab8019006607bc159829501da037402281a70f7e1e3c083403581d6063c5ba834d02c100ce15a8295032e00d416780690092023c019822d008e2fe4036808508a602ec0fd88070fc20832023c197006608b40248035059e0ad43cd84430142011c0948175200d011e0cb82b5006608b422180a1056600d4167879b009201a45fd86790be6029a019c2b3056a00d4167808f00d200cc036879b06ba012405c80390a0500ce047804900d200cc01a82cf00320ad402c80b30f360ad400c8197006600d40348049015a023c1598e67016e1ba402340b788a604a41254047873e02dc0a680470ad902de1dd85b88167065c056839f0e720a542cb8bfb233a4b8c074807901660d3c1c682e52812114a059c2cf0be502b616785ef0b2e0eac5fd819f0cf217cc74a4059811e012401a82cf056a0acc0058059015a05fc0fb8524815b01a45fc808f006600d41cf8739032e0ad40568453010a0eec1fd40ad8016023c0248033006a0e7c39c819705660a5405681f70ada0cf496d87db044902b60cb85bd006a00cc1cf8739052a012404082430b161f9c3ef808f05a207c411440a7817240ba024c049011f05cc019408583920b6a036c2b3016d012601a803303c60ad40ca404781020c7c88f8e0a806b00d4023805700920b7401a804700ae0124005806188c206fc17b40498e9e00ca01ac035003246a402340358066065c15a8295006a015c1b984a51c1608b43d687ed00c211d201ac2b5032e0acc14a8035080e12940a48bf9008a11d402480b70aa1012611681fb025e0c6a023c0c3006500d6a1683cb03ba0f1c115403380320ad40198047091a015c8d48034808f0ad400c803308920f9c0cb82cf03c60e6c024831f0fce1fec023803517f63fe405685f327f100d615982b5003200cc34b8027016e00d2023c2b5003211241cd83e703c6065c1598033059e012418f87eb250e1f8c9488697004e01b42bf94dd0a9a494418a8be922e2011a036c3e7056a11240f182cf01c9012603c808125c615fa019c44907ce065c14a845f0066002c18a80a1037e015c24681e3073628240698785063d00ce22f857f06aa020406783a1014d006601981970032023c15a804900ae03340438355038e)) (q (ReplayFast.packedGroup 6 0x21d4453404b8b6246240d9804b06ea5122071c00b01cd032606480c481bf0a0c13591230fae446a06dd1f523f609ac90240298052103206cd1e323ca09ac8f440d5850e03ca068c5c51501033e6098305299e1922059d17d0165026e04d84d6816702cc067913d04d24522067c29704f644da065d12d225609bc89840c981d6033a063d225242609bc90e40c589ee15fa060c01907d902ce8a2913904de4542050c0190379027629a845e812f3fd40cb408f821a040c13782f523ed01be34b802707ce1204091406d80160b7a012c06d0d620a8c60c874f004901b601282a505521d545bb402580da0a94154802480db2ec41518c1680cb0b4c69b40599a7e2a5c16283a50812095a01eca9702422a4a00bc069015202cc0738011003e0a5400b803d018a032c05083dd00ca016425592b50aee3d447a6828304d63d4c3eb8f4a80b34ad47a3403d807a005c00f92b5052a027201ec01f002202a405980e7002e00f414a92b500b201bc047857701a9016600f92b5002202a405980e7002e00f414a806d298e01642bb80c880db02a4255801f256a017c00880b301ce005c01e8295018e1aec36280d900da399c0688457012e030206cc6c5256a5354387861d01a2034a063c01f256a004414a825d29aa1c3c06380d101a900f695a803c80db0fc41ba8612807b0a5407a938d009e016412e841d007a12ac0374059852a531c0368aeb051a12ac02c81e70039032626d82a0812f025c14f8b7f010628e2063c61d045e04d204bcba9147e2b645d88b95174e0e94080405985520a8c0d68c0f0132075a00bd1a7015202cc0738011003e0a5402f802b00c6025c027804d01b20164064808f002e031c2d785c2802f081400b868c80b30134027805920c640dc8249003039a037a02cc05101b6013402780e32002416413584f320a6011402c826281c709c40e68fff206a411406fc217061e2e6206dc0db01be4194138905c81bf0994141905881b7418c82d827b20d50366015806300a2013c14a84ab08ce01bc047828d1156034e069905520b609bc83540d381a6414417a905c81a709ac1419056811f023c15682a901a5023e06c80a3011e2cb206ccba9055634d2069cbcb01462b8a068c1cf055214aa063c28f008903067a58f5105ea3d4a05dc0b71fc63f5c1358fcc816f02dc7e5826f1fa902de14182f51f8d02ce14a80b180be0fb2057c0030bbe1c8c3909156815306f414a823d28721a5c013823d01520a8c0b940a9803613b202ac05500890046008829502f60fb2039c13103e206440dd8a4c80cb53340dd8a3f053a299a012c75b16ed004614a817702e205ec11e85430a82039c054800d004a01cc9be94cf26ea02bc11983ad00c6477400880b1012e02cc2a7838300c902ce2c7829500de12ac336918b088e1a52058c295060e02742e085bf00ca01bc31384ab089a1bba032c32100c902bea638065136612a2039c295060a0e1c177870f00e60dd41d6823a80e74fec0324025815208f42a0804501ce150c0bd817102ee007c06280d1004a0f740fe80af060a4ad401794d503d201cc031809504aa025c9fd84ab0e121862057d2b526fa07f406880c500e600ac03194cf012e4dd4255906480e7032c0628045052a3d1c79f8f491ea63d2c052917700e502a611e80e70a86007c05480c5019603440128679256a066c8338f5909560842054c23d01ce150c00f8679015e02a495a90188153032406091531f0600dc6ef8211071202a2057c0fb055213ea054d141229a09bc8b140a78e3a44b2052c163007d027e092830c80e7027c0928121099a0cb482f871d0e6601ca04fca970242133438e8733022e417c039d06120ba12ac31292a0807f05140e1803e808f07340b19144807f06ec54a40218152011a00fc01f00420d8c9f08073007e150c2a085e302f61c248c494e9013e012c02280a70122032c068915b1f8a3f841eb84ab25fe094c0528fd3010b058c0428d30807f008400f80f7007d02b6056828304d6493a056d26f04de492a052cfdd2962418201fc01f007e0a7c1548767171100fe01f801f00424f8473380730b6202b402285c306c602945338c6916f6020c635821122fa058c7de82171f4502960108363053a28fc2d880730b862e9c04180ad008a007c5d480a5042245f40b186091e9902b600f8609176d029e384842900060a7c0c2406f8a5e01ba039c093003e01cc2f680a717e60a8c5c340a785320a745b9407387960a546de4021803e008400d85d88043007c01082990115008600f80730b39007e00f80210379026e38086fd1a3d01b603682a905560a8c60a406d80da0a9c1568b6680db087c5d7402187a222249f0801f00420094032404180620a82010c04127ca0082020c3d111120a5402292bf06c6007c02d804100be1aa2020c64b00da0104153824f1796293406f8163051e2f442a191468083192c5b98b6d03220102036c2ab054630e40f8804182c6452200fc3d1052a007c02093e1111201b41f6848302a60114001824905460592036c04107a222249f0801f00cb01143848003030a0aa41244041841e007c032823d17d204fc036820f003e015c14a801b06ba09049e3845901fe159497685f3008101b60368be9015e02c495185590ac604fc107801f00ae0f442a280e3027203bc0bd829505de00ac01884eb0136) (ReplayFast.packedGroup 6 0x24602a8091012e0322074c1270ca9033e06780e9052e09a492e40e9a48209ec92640cfa4ca06a4929402d80f600b2064c6fd00a502de0dd84a68107192c365801280f701ec914826b242d01ee20c826f0201010602b80410025014e11381c303762a7a016c02d244100de077809f024200da028c0fb013d0106074801b095d00de33c811b03364922014c057006e00a4009403780ae01bc02680510216156c013402da4220bd490f4029806e03dc02f805702ae018c015802d019a03240be80290082429c85290a9269a0bd4855404189de010431c81290a1e014c90a871f2435014e163912f1f8202fc95a9048808301ec020850f242244b490f92210992192c076809e80830104908934d242d0106020934d00f9010603d9229226248cc26494c307dd00a602b805f00c600b40be80c9005601ec066802f006e03dc03784ef02ae00a4436850f269a014c0418041016e033c8eb8213147a291c18884c924dd033e326812b031a13247f140b7858e02dc057818d0e423fa205bc221148e048452180a903222932020c07b016e088439b91cb059a010492540b780f644f49278323239a0c441234083816e088406782f5216a4214041909c819f422485f90a101070c4404140b7a182422c85183110426020e56b81bb1479014e03d808300a6424c84d82f52131014e8eb8053031a43f488282c72205020e7c98f9505ea3e32029c083016e464c0299194816f0bd426491b306222a22041d1ab2362014e10d8041862228f2014c05f005a0324015807b019a00bc01b80f700ae010426d80530052466487f90950992027c075864a8053015c02f80f7005600b406680c90082136c03d8029213e084c04180b7147a0b5c18890bb276a42f2041d087216e0aec095402980ae017c01b80f7005600bc01680cd0082136c02985fb00f6033c88991471ef2084c2648913148e1f3404193030051033e16a805700be00dc07b802b005e00b406680c90082136c02980cf016e06347ea84c9025706ec0ac40cf8426087498891ba816f017c016802b00f600bc0678a3a80a701ec89b90af1f8e463c8e4818d05aa084c1238a3b06220c149da92428083017c01680c9005601ec066802f006e03dc02b8041025602dc39b90b723320634110805301d601ca095d23f24aa42e47eb84c9031a291c1a38a888253484490f9221058e429a07bc06f00ae012c25b814b0ae6018a01bc06f00ae00dc0a5938c806f07a4131806f256200c402f80372336461c87f80cd024e4774031812b0276056c02790d322e6068c10d8646806f04a420080572562017c07b921f225a00c48ee8265208a487401b80bf1f7904a6131806f256200c40949149019a049c8ee80630276056c82e804f21d2068c34791d082531cdc1318057256200c492a888b0e5a4962093c009287d040690a8283242103f6080873501f9049692392150e5a4922091c60525d1047625b8108807b027c01e81210659046e15d809e823349ac137925680174fc400541178332002a088c18300150436a6f800a821709fc00541099f22002a083c5f1001504164f2800a8207139c005407d80fa002a078c267001503a64fa800a81cf042400540e1847e002a064c61f001503162ed800a816b02d4005401d803a002a061d4e9001502ae6e1800a8153170c00540a196d2002a04ec63d0015025e9f0800a81174624005407b914e002a037c5af001501b62df800a80b7150c00540578a82002a025c58d001501262d8800a807312ac00540338b92002a013c5c70015008e2e0800a8037163c00540138b96002a006d39500150006034800b003600042af89f5001a024c25580ff008a05ec00585430cf2159c1c2817702e20b640d980e109f62c3c01181bb1ced00361c2817b07d10006013801b00020e2c0099397001a0c040bb84df0231009e03d93970019006e078800b837a08f4019801b004e002ca1c8188804f06f411e8027090200e2013c027037a08f4074806e8073006c0058188804f002c04e80c90036015c0de823d006602aa00dc01b037a08f4019800b018a071c04e80a90d2e025c5fc83cb004e012404b87090432016c0e2401b8016031400d800b047a06f401980c5038e50e404e401b83760b7a005c01b047a002c09e803901720284036804b0cf22fec081809c80db0284036823c809704f4025809d037a1a5c11e808b0142009c0058039017200cc17481bf20124064061874701ce0a22025c23d001606f40198bfb0095040e0ab81bf02060d8480540a1814208f2081c3510692154206ec24d01ba1d4411840a1878e0eac05083ea82034864918922b058e42b207fc23908d900569949081002903ee09080ef865a0c4a071c0fb05fa0822066c0e3028e03bc06684b281fb492492c826f24d9038e9f8823d27e2038a025c5f3009503de9108263242103d61af80c081df15040c140ed80d203ae00c80b081d305cc151819481cf0b0c19f81a481cb12d414581aa812f06f411e809700d1038e04b81bc819b08f404bc0192871016e02d816323fd021e12891e480c3058c81d404b817202a401c90408037018402580cd0036039a025c06100ae012c4d08087037e025c946806c812f02844d0406180ae012c8d4928b1342018400c809680c3015c02591a9037a26849468697004e1d3c030404b81c60684025804d0ffa))) (q (q (ReplayFast.packedGroup 6 0xf1c04b849b256a00cc0128779004500ce018832508c64204001806b009a01da016c019008a00a495a801922fa00bc02a805f000222b4384870513660f1c019802505421de40168293003e0a3c08c812480670b2c018841721020224080401b804e0064019801b256a025c384401b805e009c03c80190066006c8be805f000200940189081005a22b4058800105720f24149402d87020de41f4401b803245f4017805f075200b4012803108c6119400d827307d100ce017805f006602bc05f904e8067041c95a402f810602c2016c0b1055e02e4014c3cb0169009e00084ae804b034c15080bf0175006e00d81e9001211da011c3c706620ddc994401f816e03da00ec0010c9500660008040802f00440dd816c80230344374836c801b1c2407b84a70a1a136438086fd013606c46334009800200241af80928013016c004810f000d0026087805b009604242b18026800b1a4414080c48007000c00281f31fa9001627881f480073db47f484f31fb900060008003008a001400680390fae000c002800d22ee1b2c02a8039051e03ac00b8097001247dc05280108013005c0758005001a1b2c362800300aa00e4012821100ba00242fb825d01f2192413a838e802f03ac001800500aa00e400b821100ba000c002800d22ee1b2c362803901b6036400c8011003a131414591f1010a47da00ec003000a45dc3658055007200740b18faf23de0b1422d80a101dd00760018055007e028469840118022447200cc08707b6004606f9120801b000c8be8003008a0044006800300aa0a84075803f051e058c92a805f0e6600b2008c0050072000c01884150c160352006c01f012e000c3848011001a0a840478019012100360028039001900460028039001600360508252801702b405e924305ea497a004c6290416192415885f6800f00c493840058002004a001c06f00ae02a4001800d082206e426180cd00ae16ec07940038006001ca678679000a033402b806f002200240a08bb706120542004c0f5000a002c01c800300ae0022008c4270541002604e811b00a207f49234007800a015c014841909de055c088816902de01ec39480fc800b002c01c84910006033402b8117269a044403e814102d205bc312870701824d3403e93b50dbe03ec01b804301fe01940ac80a3013201643b38ac08007015c001811d0ffa0432001c057023a043c02584b709c6149c213400180ae00cc8be805b0072094c036817b018201140b88055000206cc001805301de027c01f873b088a1604090816324223b9c39480e48007011c02b803322fa016c01c825302f6030400286c50d92032c01e871d0246000a002c03900ae01140768f79226e452c22d80fe800300040238057006645f402d803904a605ec060804502ee01541bf8375000a1c241438097079a02e400488b925d2004407f806502c6001c7bc845b22950046077809f007e066c0908163248100260198057000a1c241e68097017245f40bd80c10d920042002c057006645f40bd80c102ee002400286c50d920dd41bf805b10d215f401e400586ea00040238057006645f402d803904a605ec0608171003a0f443598004803b0304011860901160f4c185833480130004023803302f605c42ea85dd00120074324802387020dd406086cd056e1854017870f23ba0cd404583d2803b0e0c01986c90bba158402b917d0072008c036817b018200f407486da801317842ee838307020dd40238057006645f401c802300da05ec060800905621acc30a85610e1e00f430e80750db500261e8804700ae00cc8be805b0072094c0bd80c102e200160228055000a007404886fd0012029a00ec0ed1fb9001604686fd00060ebc077400180ae00cc8be803902f60304022817700aa016c33d856f0d761b0c038801d011a00041bf83750766013c01e867910d2524c1e8806103020012027c7090c561c141e69492800300cc01c805700aa01c400e808d0d861aec33d804700da05ec060804502e2016c0d9806103020f14002862b01c21c1403383ff0bc2013c0008062800b1bf4001800501de027c2288581048901c601986c30d7600e42b7804700ae45f40bd80c102ee016c12e803d0cf20bb417d886903aa524a033c7090c561c1436f832e80c300e4251801c808f015c019803900aa084201ec057007a0112008c057008a019400880d700c100f6032801102c647f439291f88067015c8be803d02f603040238067009200cc00d80c880cf015c02a806700ae01140818002808f00f402b817b018201543848097008e019e0e6803e807b015c0bd80c1008a05c402d917d007a19e403380c700e2033c871406783d200c4131806721020854358403d82ee05ec02d803d26fa535a01ec05b00ae01540bd80c1008a45f40b8810b007a006c0788471020a19b404a403d8d7a00f2085c04902ba1824045403d81da451490e923d07b600f2067c7290e3a49a2063c0c70e52033a023c057008a011c03241038dfa011c1118d38820312e436c8102801313f40b18009218d03de30b80f70eae2afa07bc67d0d0229da063c0c701ee09a414b922081f70c0c18283ad263503de90b827b242103b60b1806481930b8407f4065846a019205ec0ad24b500266c281211b2d001e89f9137090a4032000c06d00460024003844b017a15d4013837d0001) (ReplayFast.packedGroup 4 0xa1c97480b9003e11ac00b80dd20f5002608b8019001e004400c805f022e001400080088023001405c80190e12045c007800500020044455800d01ba41f2008c019022e017c00280010015003e08981bb097e0b8a005c7090d22003400340098e121a440068034800f48bc38e9276800b006402a800300b60f24a16867927ca00740008005018605ec04a92b507da001c00880e302da06740dd80811efd001e00391330e66458a003c00100e63fb405f9074800b05c4001c013004e041c000802f004e000c00c917d008a015495a800500160064017860b050e006a002c001259200648be802f0162015402f82af012a0094018840f03d2182c9c680072102047c007909680070064017802722fa0114058805500be000c0028097256a00241578207012a00949c693eb296a18ac00740098002002c018841708ca0024293828f20961a44126819122b2007c935400b8d220a84069801f049a0644147926a800b000c00c802f22fa01140118005256a009403c870900150016058800101560014014863704fa399a011c019005e017c003803b0e12006e02f816a80070064017917d008a006c0168023001600c419288b10005002e00c917d00aa002c15080bb022600ac0dd84bf00920f2c07390de8047017c017802d00360064013917d008a)) (q (ReplayFast.packedGroup 2 0x5c4003801925da535401083370aae09b2004c00300b6001c02f8117000a0064000817104c64cd49be8031018600542e9800d00161c948b4400780020014003805f29c5001e000864b0006003c02f800900b6045c23580170cf200140008691003e001c3999236801f002408b80050006016c00c80010d0e) (ReplayFast.packedGroup 1 0x1a400080930002006400380090006192c05940038012017c1f68007000a006400093110006032c00581150571002e384807e8007017c1f680032622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27909 : (runProg 6 (evenMask 217) (s27909,get4 s27909 0) p27909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h8 h60 h64 h68 h72 h80 h84 h100 h103 h124 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7060,(R u1 Z3 1)⟩,⟨Z960,Z5025,Z7660,Z960⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z6112 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3759,(R Z7188 u80 80),(R u8 Z261 8)⟩,⟨Z1184,(R Z5125 u126 126),Z1184,Z1184⟩,⟨Z1990,(R (R Z5549 u100 100) u126 126),Z1990,Z1990⟩,⟨Z2797,Z6349,Z2797,Z2797⟩⟩,⟨⟨Z491,Z4231,(R Z7403 u80 80),Z491⟩,⟨Z1355,(R Z5227 u103 103),Z1355,Z1355⟩,⟨Z2211,Z5675,Z2211,Z2211⟩,⟨(R u60 Z3009 60),Z6576,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4707 u127 127),Z7506,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z5792 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,(R Z6941 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,Z7084,(R u1 Z41 1)⟩,⟨Z1004,(R Z5053 u127 127),Z7699,Z1004⟩,⟨Z1791,(R Z5467 u100 100),Z1791,Z1791⟩,⟨(R u49 Z2591 49),Z6152,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3823,Z7220,(R u8 Z308 8)⟩,⟨(R u8 Z1211 8),(R Z5148 u100 100),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2043 8),(R Z5579 u126 126),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2846,Z6412,Z2846,Z2846⟩⟩,⟨⟨Z511,(R Z4364 u126 126),(R Z7427 u80 80),Z511⟩,⟨Z1390,(R Z5256 u126 126),Z1390,Z1390⟩,⟨(R u60 Z2245 60),(R (R Z5707 u126 126) u127 127),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3061 60),Z6644,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z724,Z4926,Z7540,Z724⟩,⟨(R u29 Z1508 29),(R (R Z5361 u84 84) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),(R (R Z5831 u103 103) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3427,Z6961,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,Z7115,(R u1 Z100 1)⟩,⟨Z1114,(R (R Z5078 u84 84) u100 100),Z7738,Z1114⟩,⟨Z1839,(R Z5497 u126 126),Z1839,Z1839⟩,⟨(R u60 Z2648 60),Z6224,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z356 8),Z3884,Z7281,(R u8 Z356 8)⟩,⟨Z1254,(R Z5176 u126 126),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z5612 u100 100),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2873,Z6464,Z2873,Z2873⟩⟩,⟨⟨Z545,Z4527,(R Z7450 u80 80),Z545⟩,⟨(R u60 Z1417 60),(R Z5284 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2275,(R Z5737 u127 127),Z2275,Z2275⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6886 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z784,Z4961,Z7576,Z784⟩,⟨(R u29 Z1567 29),(R (R (R Z5380 u84 84) u100 100) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2472,(R (R Z5871 u126 126) u127 127),Z2472,Z2472⟩,⟨Z3465,Z6985,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3716,Z7143,(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z1146,(R Z5101 u127 127),Z7789,Z1146⟩,⟨Z1948,Z5526,Z1948,Z1948⟩,⟨Z2755,(R Z6308 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z420 1),Z4155,Z7336,(R u1 Z420 1)⟩,⟨Z1330,(R Z5203 u84 84),Z1330,Z1330⟩,⟨Z2182,(R Z5649 u127 127),Z2182,Z2182⟩,⟨Z2946,Z6520,Z2946,Z2946⟩⟩,⟨⟨(R Z586 u4 4),(R Z4616 u126 126),(R Z7475 u80 80),(R Z586 u4 4)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5309 u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R (R (R Z5766 u100 100) u103 103) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3274 64),Z6908,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z883,Z4991,Z7630,Z883⟩,⟨Z1637,(R (R Z5414 u84 84) u127 127),Z1637,Z1637⟩,⟨(R u113 Z2515 113),Z6068,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,Z7014,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7070 u80 80),(R u65 Z20 65)⟩,⟨(R Z983 u84 84),(R Z5031 u103 103),Z7671,(R Z983 u84 84)⟩,⟨Z1735,(R Z5453 u127 127),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6120,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3764,(R Z7195 u80 80),Z281⟩,⟨Z1195,Z5131,Z1195,Z1195⟩,⟨Z1999,(R Z5559 u103 103),Z1999,Z1999⟩,⟨Z2820,Z6360,Z2820,Z2820⟩⟩,⟨⟨Z498,(R (R Z4276 u84 84) u100 100),(R Z7407 u80 80),Z498⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2223,(R (R Z5685 u103 103) u126 126),Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),Z6588,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4906,Z7514,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5338 u84 84) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R Z5806 u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3392,Z6947,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7088,(R u1 Z45 1)⟩,⟨(R Z1015 u4 4),Z5062,Z7712,(R Z1015 u4 4)⟩,⟨(R Z1815 u100 100),(R (R Z5472 u100 100) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2605 113),Z6160,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z315,Z3854,Z7241,Z315⟩,⟨(R u8 Z1218 8),(R Z5153 u100 100),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2051,(R (R Z5586 u126 126) u127 127),Z2051,Z2051⟩,⟨(R u64 Z2851 64),Z6426,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z522,(R Z4415 u126 126),(R Z7432 u80 80),Z522⟩,⟨Z1396,Z5261,Z1396,Z1396⟩,⟨(R u60 Z2250 60),(R Z5717 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6660,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z747,Z4933,Z7544,Z747⟩,⟨(R u93 Z1528 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2396 45),(R Z5845 u126 126),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3436,Z6966,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,Z7121,(R u1 Z104 1)⟩,⟨Z1119,(R Z5082 u84 84),Z7751,Z1119⟩,⟨(R u109 Z1906 109),(R Z5504 u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z6252,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z363 8),Z4051,(R Z7298 u80 80),(R u8 Z363 8)⟩,⟨(R u93 Z1292 93),(R Z5182 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z5620,Z2151,Z2151⟩,⟨Z2882,Z6474,Z2882,Z2882⟩⟩,⟨⟨Z550,(R Z4551 u127 127),(R Z7455 u80 80),Z550⟩,⟨(R u60 Z1423 60),(R Z5288 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5746 u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3183,Z6890,Z3183,Z3183⟩⟩,⟨⟨Z790,(R Z4969 u100 100),Z7588,Z790⟩,⟨(R u93 Z1581 93),(R Z5386 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6036,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3491,Z6993,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u84 84) u100 100),Z3722,Z7150,(R (R (R (R u68 Z193 68) u72 72) u84 84) u100 100)⟩,⟨Z1151,(R Z5105 u100 100),Z7815,Z1151⟩,⟨Z1965,Z5533,Z1965,Z1965⟩,⟨Z2764,(R Z6316 u80 80),Z2764,Z2764⟩⟩,⟨⟨Z459,Z4167,Z7364,Z459⟩,⟨Z1336,Z5208,Z1336,Z1336⟩,⟨Z2186,Z5656,Z2186,Z2186⟩,⟨(R u60 Z2959 60),Z6536,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4643 u103 103) u126 126),(R Z7483 u80 80),(R u68 Z593 68)⟩,⟨(R u29 Z1469 29),(R (R Z5317 u84 84) u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),(R (R Z5772 u100 100) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3278 64),Z6923,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z907,(R Z5000 u126 126),Z7636,Z907⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5421 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2523 49),Z6080,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3531,Z7020,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R Z7074 u80 80),(R u65 Z24 65)⟩,⟨Z990,(R Z5040 u126 126),Z7688,Z990⟩,⟨(R Z1759 u100 100),Z5457,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2575,Z6130,Z2575,Z2575⟩⟩,⟨⟨Z292,Z3793,Z7202,Z292⟩,⟨Z1199,(R Z5137 u127 127),Z1199,Z1199⟩,⟨Z2030,(R (R Z5564 u103 103) u126 126),Z2030,Z2030⟩,⟨(R (R Z2837 u103 103) u127 127),Z6382,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z502,Z4316,(R Z7412 u80 80),Z502⟩,⟨Z1369,(R Z5237 u100 100),Z1369,Z1369⟩,⟨Z2236,Z5693,Z2236,Z2236⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6608,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z694,Z4912,Z7523,Z694⟩,⟨(R u93 Z1498 93),(R Z5347 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),(R Z5813 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3397,Z6951,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,Z7093,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1076 93),Z5068,Z7720,(R u93 Z1076 93)⟩,⟨Z1821,Z5476,Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6186,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,Z3875,Z7250,Z343⟩,⟨Z1231,Z5159,Z1231,Z1231⟩,⟨(R (R Z2080 u72 72) u103 103),Z5601,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2856,Z6434,Z2856,Z2856⟩⟩,⟨⟨Z535,(R Z4467 u127 127),(R Z7438 u80 80),Z535⟩,⟨Z1408,(R Z5267 u127 127),Z1408,Z1408⟩,⟨(R u60 Z2256 60),(R Z5725 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6676,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4941 u84 84),Z7550,(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5371 u84 84) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),(R Z5855 u126 126),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3454,Z6974,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3686,Z7128,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,(R (R Z5087 u84 84) u127 127),Z7761,Z1134⟩,⟨Z1934,Z5512,Z1934,Z1934⟩,⟨(R u49 Z2688 49),Z6268,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z373 8),(R Z4091 u103 103),(R Z7305 u80 80),(R u8 Z373 8)⟩,⟨Z1309,(R (R Z5192 u126 126) u127 127),Z1309,Z1309⟩,⟨Z2158,Z5633,Z2158,Z2158⟩,⟨(R Z2890 u128 128),Z6484,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z561,(R Z4563 u100 100),(R Z7462 u80 80),Z561⟩,⟨(R u60 Z1429 60),(R Z5296 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3266 64),Z6894,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u8 Z795 8),Z4974,Z7599,(R u8 Z795 8)⟩,⟨(R u93 Z1593 93),(R Z5399 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6047,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z6998,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3733,Z7156,(R u65 Z226 65)⟩,⟨Z1161,Z5110,Z7825,Z1161⟩,⟨Z1972,Z5538,Z1972,Z1972⟩,⟨(R Z2782 u126 126),(R Z6328 u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z478,Z4194,Z7386,Z478⟩,⟨Z1345,Z5216,Z1345,Z1345⟩,⟨Z2197,(R Z5662 u127 127),Z2197,Z2197⟩,⟨(R (R Z2994 u124 124) u126 126),Z6548,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z600 68),Z4659,Z7490,(R u68 Z600 68)⟩,⟨(R u29 Z1477 29),(R Z5322 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),(R (R Z5778 u100 100) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z6933 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z5010 u126 126),Z7645,(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6086,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,Z7029,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7079 u80 80),(R u65 Z28 65)⟩,⟨Z996,Z5047,Z7694,Z996⟩,⟨Z1765,(R Z5463 u127 127),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6144,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3813,Z7208,(R Z296 u72 72)⟩,⟨(R u8 Z1204 8),Z5143,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2034 8),(R Z5571 u127 127),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2841,Z6402,Z2841,Z2841⟩⟩,⟨⟨Z507,(R Z4340 u103 103),(R Z7421 u80 80),Z507⟩,⟨Z1382,(R Z5246 u127 127),Z1382,Z1382⟩,⟨Z2240,(R Z5700 u126 126),Z2240,Z2240⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6624,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4919 u126 126),Z7532,(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5355 u84 84) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z5824 u103 103),Z2382,Z2382⟩,⟨Z3417,Z6955,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z7107,(R u65 Z69 65)⟩,⟨Z1099,(R Z5074 u84 84),Z7728,Z1099⟩,⟨Z1829,(R Z5484 u103 103),Z1829,Z1829⟩,⟨Z2628,Z6204,Z2628,Z2628⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3880,Z7259,(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5167 u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),(R Z5608 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,Z6452,Z2867,Z2867⟩⟩,⟨⟨Z541,(R Z4511 u127 127),(R Z7445 u80 80),Z541⟩,⟨Z1412,(R (R Z5275 u100 100) u126 126),Z1412,Z1412⟩,⟨(R u60 Z2262 60),(R (R Z5731 u103 103) u127 127),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6701,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z778,Z4952,Z7567,Z778⟩,⟨(R u29 Z1557 29),(R (R Z5375 u84 84) u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u64 Z2452 64),(R (R Z5862 u126 126) u127 127),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3460,Z6980,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,Z7137,(R u65 Z128 65)⟩,⟨Z1142,Z5093,Z7779,Z1142⟩,⟨Z1942,Z5521,Z1942,Z1942⟩,⟨(R u113 Z2720 113),(R Z6294 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z377 8),Z4131,Z7318,(R u8 Z377 8)⟩,⟨Z1323,(R Z5197 u84 84),Z1323,Z1323⟩,⟨Z2164,(R Z5642 u127 127),Z2164,Z2164⟩,⟨(R u113 Z2921 113),Z6504,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z566,(R Z4592 u103 103),(R Z7469 u80 80),Z566⟩,⟨Z1440,(R Z5302 u127 127),Z1440,Z1440⟩,⟨(R u109 Z2313 109),(R (R Z5759 u100 100) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6898,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4985,Z7614,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1624 64),(R (R Z5406 u84 84) u126 126),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),Z6056,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,Z7004,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z247,Z3739,Z7165,Z247⟩,⟨Z1172,(R Z5117 u100 100),Z7840,Z1172⟩,⟨Z1976,(R (R Z5543 u100 100) u103 103),Z1976,Z1976⟩,⟨(R Z2786 u126 126),(R Z6341 u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z485,Z4211,(R Z7399 u80 80),Z485⟩,⟨Z1349,Z5223,Z1349,Z1349⟩,⟨Z2205,(R Z5668 u100 100),Z2205,Z2205⟩,⟨Z2999,Z6556,Z2999,Z2999⟩⟩,⟨⟨Z607,(R Z4687 u126 126),Z7499,Z607⟩,⟨(R u93 Z1486 93),(R Z5328 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R (R Z5785 u100 100) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,(R Z6937 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z936,(R Z5017 u100 100),Z7654,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6092,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,Z7054,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7061,(R u1 Z9 1)⟩,⟨Z962,(R Z5027 u126 126),Z7667,Z962⟩,⟨Z1723,Z5448,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3761,(R Z7190 u80 80),(R u8 Z262 8)⟩,⟨Z1186,(R Z5126 u127 127),Z1186,Z1186⟩,⟨Z1995,(R (R Z5550 u100 100) u127 127),Z1995,Z1995⟩,⟨Z2803,Z6350,Z2803,Z2803⟩⟩,⟨⟨Z492,(R Z4247 u126 126),(R Z7404 u80 80),Z492⟩,⟨Z1356,Z5228,Z1356,Z1356⟩,⟨Z2212,(R Z5678 u126 126),Z2212,Z2212⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4715 u126 126),Z7509,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5334 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R (R Z5794 u103 103) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,(R Z6943 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,Z7085,(R u1 Z42 1)⟩,⟨Z1007,(R (R Z5056 u126 126) u127 127),Z7705,Z1007⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5468 u100 100),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),Z6153,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3824,Z7221,(R u8 Z309 8)⟩,⟨(R u8 Z1213 8),(R (R Z5149 u100 100) u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u8 Z2045 8),(R Z5580 u127 127),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2847,Z6416,Z2847,Z2847⟩⟩,⟨⟨Z512,(R Z4368 u127 127),(R Z7428 u80 80),Z512⟩,⟨Z1393,(R Z5257 u127 127),Z1393,Z1393⟩,⟨Z2246,(R Z5712 u100 100),Z2246,Z2246⟩,⟨(R u60 Z3062 60),Z6648,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z729,Z4928,Z7541,Z729⟩,⟨(R u29 Z1509 29),(R (R Z5362 u84 84) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),(R (R Z5833 u103 103) u126 126),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3430,Z6962,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7116,(R u1 Z101 1)⟩,⟨Z1116,(R Z5079 u84 84),Z7739,Z1116⟩,⟨(R Z1840 u4 4),(R Z5498 u127 127),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2651,(R Z6236 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u8 Z357 8),Z3885,Z7285,(R u8 Z357 8)⟩,⟨(R u29 Z1255 29),(R Z5177 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R Z5613 u100 100),Z2133,Z2133⟩,⟨Z2876,Z6468,Z2876,Z2876⟩⟩,⟨⟨Z546,Z4531,(R Z7451 u80 80),Z546⟩,⟨(R u60 Z1420 60),(R Z5285 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2281,(R Z5741 u126 126),Z2281,Z2281⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6887,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u8 Z785 8),Z4962,Z7580,(R u8 Z785 8)⟩,⟨(R u29 Z1568 29),(R (R (R Z5381 u84 84) u100 100) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u128 128),Z6030,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3467,Z6986,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z190 68) u72 72) u84 84) u100 100),Z3718,Z7145,(R (R (R (R u68 Z190 68) u72 72) u84 84) u100 100)⟩,⟨Z1147,Z5102,Z7794,Z1147⟩,⟨Z1951,Z5527,Z1951,Z1951⟩,⟨Z2756,(R Z6310 u80 80),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z434 65),Z4156,Z7345,(R u65 Z434 65)⟩,⟨Z1331,(R Z5204 u84 84),Z1331,Z1331⟩,⟨Z2183,(R (R Z5652 u126 126) u127 127),Z2183,Z2183⟩,⟨(R u60 Z2947 60),Z6524,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z588,(R Z4619 u127 127),(R Z7476 u80 80),Z588⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5312 u126 126) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R (R (R Z5767 u100 100) u103 103) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6909,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z894,(R Z4992 u100 100),Z7633,Z894⟩,⟨Z1643,(R (R (R Z5417 u84 84) u126 126) u127 127),Z1643,Z1643⟩,⟨(R u113 Z2517 113),Z6070,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3527,Z7016,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7071 u80 80),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),(R Z5032 u103 103),Z7680,(R Z985 u84 84)⟩,⟨Z1736,(R Z5454 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6122,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z282,Z3765,(R Z7196 u80 80),Z282⟩,⟨Z1196,Z5132,Z1196,Z1196⟩,⟨Z2000,(R Z5560 u103 103),Z2000,Z2000⟩,⟨(R (R Z2834 u103 103) u127 127),Z6362,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z499,(R Z4280 u84 84),(R Z7408 u80 80),Z499⟩,⟨Z1360,(R Z5233 u126 126),Z1360,Z1360⟩,⟨Z2224,(R (R Z5686 u103 103) u127 127),Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z6592,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z671,Z4907,Z7516,Z671⟩,⟨(R u93 Z1495 93),(R (R Z5339 u84 84) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R Z5809 u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3393,Z6948,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3644,Z7089,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1042,Z5064,Z7715,Z1042⟩,⟨(R Z1817 u103 103),(R Z5473 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6164,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z316,Z3861,Z7242,Z316⟩,⟨(R u8 Z1220 8),(R (R Z5155 u100 100) u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2070,Z5593,Z2070,Z2070⟩,⟨Z2852,Z6428,Z2852,Z2852⟩⟩,⟨⟨Z531,(R Z4416 u126 126),(R Z7434 u80 80),Z531⟩,⟨Z1401,Z5263,Z1401,Z1401⟩,⟨Z2251,Z5718,Z2251,Z2251⟩,⟨(R u60 Z3066 60),Z6664,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z748,(R Z4935 u126 126),Z7546,Z748⟩,⟨(R u93 Z1529 93),(R Z5366 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2397 45),(R Z5848 u126 126),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3439,Z6971,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3682,Z7122,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R Z5083 u84 84),Z7752,Z1121⟩,⟨(R Z1920 u103 103),(R Z5505 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),Z6256,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z367 8),Z4079,(R Z7300 u80 80),(R u8 Z367 8)⟩,⟨(R u93 Z1293 93),(R Z5185 u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,(R Z5626 u103 103),Z2152,Z2152⟩,⟨Z2885,Z6476,Z2885,Z2885⟩⟩,⟨⟨Z554,(R Z4552 u127 127),(R Z7456 u80 80),Z554⟩,⟨(R u60 Z1426 60),(R (R Z5290 u103 103) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5748 u126 126),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u64 Z3216 64),Z6891,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u8 Z791 8),Z4970,Z7590,(R u8 Z791 8)⟩,⟨(R u93 Z1582 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6042 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3493,Z6994,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z194,Z3724,Z7152,Z194⟩,⟨Z1154,Z5106,Z7819,Z1154⟩,⟨Z1966,(R Z5534 u103 103),Z1966,Z1966⟩,⟨Z2773,(R Z6318 u80 80),Z2773,Z2773⟩⟩,⟨⟨Z471,Z4175,Z7370,Z471⟩,⟨Z1337,Z5211,Z1337,Z1337⟩,⟨Z2187,Z5657,Z2187,Z2187⟩,⟨(R u60 Z2962 60),Z6540,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z594,(R (R Z4644 u103 103) u126 126),(R Z7484 u80 80),Z594⟩,⟨(R u29 Z1470 29),(R Z5318 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R (R Z5773 u100 100) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3280 64),Z6925,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z926,(R Z5001 u127 127),Z7637,Z926⟩,⟨(R (R Z1656 u80 80) u128 128),Z5422,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),Z6081,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,Z7022,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7075 u80 80),(R u65 Z25 65)⟩,⟨Z991,(R Z5041 u127 127),Z7689,Z991⟩,⟨(R Z1760 u100 100),Z5459,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2576 49),Z6132,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,Z3794,Z7205,Z293⟩,⟨Z1200,Z5139,Z1200,Z1200⟩,⟨Z2031,(R (R Z5565 u103 103) u127 127),Z2031,Z2031⟩,⟨(R (R Z2838 u103 103) u127 127),Z6386,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z503,Z4334,(R Z7414 u80 80),Z503⟩,⟨Z1370,Z5240,Z1370,Z1370⟩,⟨Z2237,Z5694,Z2237,Z2237⟩,⟨(R u60 Z3054 60),Z6612,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z695,(R Z4913 u103 103),Z7525,Z695⟩,⟨(R u93 Z1499 93),(R (R Z5350 u84 84) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R (R Z5816 u126 126) u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,Z6952,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7096,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z5069,Z7721,(R u93 Z1082 93)⟩,⟨Z1823,Z5477,Z1823,Z1823⟩,⟨(R u113 Z2616 113),Z6192,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3876,Z7251,(R Z347 u72 72)⟩,⟨Z1236,Z5160,Z1236,Z1236⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5603,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2857 64),Z6436,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z536,Z4471,(R Z7441 u80 80),Z536⟩,⟨Z1409,(R Z5268 u100 100),Z1409,Z1409⟩,⟨Z2257,(R Z5727 u103 103),Z2257,Z2257⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6680,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4946 u84 84),Z7555,(R Z773 u80 80)⟩,⟨Z1553,(R (R Z5372 u84 84) u127 127),Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R Z5856 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,Z6975,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,Z7129,(R u65 Z125 65)⟩,⟨Z1135,Z5088,Z7773,Z1135⟩,⟨Z1936,Z5515,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6272,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R Z4115 u126 126),Z7311,(R u8 (R Z374 u4 4) 8)⟩,⟨Z1310,(R Z5193 u84 84),Z1310,Z1310⟩,⟨Z2159,(R Z5636 u126 126),Z2159,Z2159⟩,⟨(R Z2891 u128 128),Z6488,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z562,(R (R Z4583 u100 100) u126 126),(R Z7465 u80 80),Z562⟩,⟨(R u60 Z1431 60),(R Z5297 u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2302 45),(R Z5754 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3267 64),Z6895,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u8 Z797 8),Z4975,Z7605,(R u8 Z797 8)⟩,⟨(R Z1604 u127 127),(R (R Z5401 u84 84) u126 126),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),Z6050,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,Z6999,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3735,Z7159,(R u65 Z232 65)⟩,⟨Z1167,Z5111,Z7830,Z1167⟩,⟨Z1973,(R Z5540 u126 126),Z1973,Z1973⟩,⟨Z2783,(R Z6332 u80 80),Z2783,Z2783⟩⟩,⟨⟨Z480,Z4196,Z7390,Z480⟩,⟨Z1346,Z5217,Z1346,Z1346⟩,⟨Z2198,(R Z5663 u100 100),Z2198,Z2198⟩,⟨(R (R Z2995 u124 124) u126 126),Z6550,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z601,(R Z4667 u126 126),Z7492,Z601⟩,⟨(R u29 Z1483 29),(R Z5323 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R (R Z5781 u100 100) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R Z6934 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z932 u84 84),(R Z5011 u127 127),Z7646,(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6088,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3542,Z7034,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7080 u80 80),(R u65 Z34 65)⟩,⟨Z998,(R Z5049 u126 126),Z7695,Z998⟩,⟨Z1770,(R Z5464 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z6146,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3816,Z7209,(R Z297 u72 72)⟩,⟨Z1205,Z5144,Z1205,Z1205⟩,⟨Z2036,Z5573,Z2036,Z2036⟩,⟨(R u64 Z2842 64),Z6404,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z508,Z4350,(R Z7424 u80 80),Z508⟩,⟨Z1383,(R Z5248 u100 100),Z1383,Z1383⟩,⟨Z2241,(R Z5701 u127 127),Z2241,Z2241⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6632,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4920 u127 127),Z7533,(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5357 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z5826 u103 103) u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3418,Z6956,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z7109,(R u65 Z70 65)⟩,⟨Z1107,(R Z5075 u84 84),Z7730,Z1107⟩,⟨Z1830,(R (R Z5486 u103 103) u126 126),Z1830,Z1830⟩,⟨(R u60 Z2645 60),Z6208,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3881,Z7262,(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1251 u72 72),(R Z5168 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2116 109),(R (R Z5609 u100 100) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2869,Z6454,Z2869,Z2869⟩⟩,⟨⟨Z542,(R Z4515 u100 100),(R Z7446 u80 80),Z542⟩,⟨Z1413,(R (R Z5276 u100 100) u127 127),Z1413,Z1413⟩,⟨Z2264,Z5733,Z2264,Z2264⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6703,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u8 Z779 8),Z4957,Z7569,(R u8 Z779 8)⟩,⟨(R u29 Z1564 29),(R (R Z5376 u84 84) u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2453,(R Z5864 u126 126),Z2453,Z2453⟩,⟨Z3462,Z6982,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,Z7138,(R u65 Z129 65)⟩,⟨Z1143,Z5096,Z7780,Z1143⟩,⟨Z1943,(R Z5522 u100 100),Z1943,Z1943⟩,⟨Z2734,(R Z6300 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z4132,Z7320,(R u8 (R Z378 u4 4) 8)⟩,⟨Z1327,(R (R Z5198 u84 84) u100 100),Z1327,Z1327⟩,⟨Z2176,(R Z5645 u126 126),Z2176,Z2176⟩,⟨(R u113 Z2927 113),Z6508,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4595,(R Z7470 u80 80),Z568⟩,⟨Z1442,(R Z5305 u126 126),Z1442,Z1442⟩,⟨(R u109 Z2314 109),(R (R Z5760 u100 100) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6899,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4986,Z7616,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1625 64),(R (R Z5407 u84 84) u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2511 113),Z6062,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3508,Z7006,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u8 Z250 8),Z3741,Z7167,(R u8 Z250 8)⟩,⟨Z1173,(R Z5119 u103 103),Z7844,Z1173⟩,⟨Z1983,(R Z5544 u100 100),Z1983,Z1983⟩,⟨Z2787,(R Z6342 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z486,(R Z4215 u100 100),(R Z7400 u80 80),Z486⟩,⟨Z1351,Z5224,Z1351,Z1351⟩,⟨Z2207,(R (R Z5670 u100 100) u126 126),Z2207,Z2207⟩,⟨(R u60 Z3002 60),Z6560,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u68 Z611 68),(R Z4691 u127 127),Z7501,(R u68 Z611 68)⟩,⟨(R u93 Z1487 93),(R Z5329 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z5788 u100 100) u126 126) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,(R Z6938 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z941,(R (R Z5019 u100 100) u126 126),Z7655,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6096,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3566,Z7055,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7066,(R u1 Z18 1)⟩,⟨Z979,(R Z5028 u127 127),Z7668,Z979⟩,⟨Z1733,Z5449,Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6115,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3762,(R Z7192 u80 80),(R u8 Z263 8)⟩,⟨Z1193,(R Z5128 u100 100),Z1193,Z1193⟩,⟨Z1996,Z5552,Z1996,Z1996⟩,⟨Z2807,Z6351,Z2807,Z2807⟩⟩,⟨⟨Z496,(R Z4251 u127 127),(R Z7405 u80 80),Z496⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2214,(R Z5681 u103 103),Z2214,Z2214⟩,⟨(R (R Z3046 u124 124) u127 127),Z6582,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4731 u126 126) u127 127),Z7510,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5335 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R (R Z5795 u103 103) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,(R Z6944 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7086,(R u1 Z43 1)⟩,⟨(R Z1010 u4 4),(R Z5057 u84 84),Z7706,(R Z1010 u4 4)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5469 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2603 113),Z6154,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3825,Z7238,(R u8 Z310 8)⟩,⟨(R u8 Z1215 8),(R Z5150 u100 100),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2048 8),(R Z5582 u126 126),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u64 Z2848 64),Z6420,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z518,Z4379,(R Z7429 u80 80),Z518⟩,⟨Z1394,Z5259,Z1394,Z1394⟩,⟨Z2247,(R (R Z5715 u100 100) u126 126),Z2247,Z2247⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6656,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z745,(R Z4929 u103 103),Z7542,Z745⟩,⟨(R u29 Z1510 29),(R (R Z5363 u84 84) u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z5837 u103 103) u126 126) u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3433,Z6964,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,Z7119,(R u1 Z102 1)⟩,⟨Z1117,(R (R Z5080 u84 84) u103 103),Z7745,Z1117⟩,⟨(R u45 Z1873 45),(R Z5501 u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2675 u100 100) u124 124),Z6244,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z361 8),Z3886,(R Z7293 u80 80),(R u8 Z361 8)⟩,⟨(R u93 Z1281 93),Z5179,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R (R Z5615 u100 100) u126 126),Z2136,Z2136⟩,⟨Z2878,Z6470,Z2878,Z2878⟩⟩,⟨⟨Z547,(R Z4547 u126 126),(R Z7453 u80 80),Z547⟩,⟨Z1421,(R Z5286 u103 103),Z1421,Z1421⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5742 u127 127),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u64 Z3169 64),Z6888,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4964 u126 126),Z7582,(R u8 Z786 8)⟩,⟨(R u29 Z1569 29),(R Z5383 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2483 u80 80),Z6032,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3488,Z6990,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),Z3719,Z7146,(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨Z1148,Z5103,Z7805,Z1148⟩,⟨Z1962,(R Z5530 u126 126),Z1962,Z1962⟩,⟨Z2757,(R Z6312 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R Z4159 u103 103),Z7355,(R u65 Z446 65)⟩,⟨Z1333,(R (R Z5206 u84 84) u126 126),Z1333,Z1333⟩,⟨Z2184,(R Z5653 u100 100),Z2184,Z2184⟩,⟨(R u60 Z2950 60),Z6528,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4620 u127 127),(R Z7477 u80 80),(R Z590 u4 4)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5313 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z5769 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6920,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z905,(R Z4994 u103 103),Z7634,Z905⟩,⟨(R Z1653 u80 80),Z5419,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),Z6072,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3528,Z7017,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7072 u80 80),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R (R Z5034 u103 103) u126 126),Z7683,(R Z986 u84 84)⟩,⟨Z1737,Z5455,Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z6124,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z3769,(R Z7199 u80 80),Z290⟩,⟨Z1197,Z5133,Z1197,Z1197⟩,⟨Z2001,(R Z5561 u103 103),Z2001,Z2001⟩,⟨(R Z2835 u127 127),Z6370,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z500,(R (R Z4307 u84 84) u126 126),(R Z7409 u80 80),Z500⟩,⟨Z1363,(R Z5234 u127 127),Z1363,Z1363⟩,⟨Z2225,Z5688,Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),Z6596,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z682,Z4910,Z7519,Z682⟩,⟨(R u93 Z1496 93),(R Z5341 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),(R Z5810 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3394,Z6949,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3645,Z7091,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u29 Z1044 29),(R Z5065 u103 103),Z7716,(R u29 Z1044 29)⟩,⟨Z1819,Z5474,Z1819,Z1819⟩,⟨(R u113 Z2613 113),Z6180,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z320,Z3866,Z7245,Z320⟩,⟨(R u8 Z1221 8),(R (R Z5156 u100 100) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5596 u126 126),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2853,Z6430,Z2853,Z2853⟩⟩,⟨⟨Z533,(R Z4431 u100 100),(R Z7435 u80 80),Z533⟩,⟨Z1406,Z5264,Z1406,Z1406⟩,⟨(R u60 Z2252 60),(R Z5723 u126 126),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3067 60),Z6668,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z750,(R Z4936 u127 127),Z7547,Z750⟩,⟨(R u93 Z1531 93),(R Z5368 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),(R Z5849 u127 127),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3451,Z6972,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3683,Z7125,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,(R Z5084 u84 84),Z7756,Z1124⟩,⟨Z1924,(R (R Z5508 u126 126) u127 127),Z1924,Z1924⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z6260,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u8 Z368 8),(R Z4083 u100 100),(R Z7301 u80 80),(R u8 Z368 8)⟩,⟨Z1304,(R Z5186 u127 127),Z1304,Z1304⟩,⟨Z2156,(R Z5627 u103 103),Z2156,Z2156⟩,⟨(R Z2888 u128 128),Z6478,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z555,(R Z4555 u100 100),(R Z7458 u80 80),Z555⟩,⟨Z1427,(R (R Z5291 u103 103) u127 127),Z1427,Z1427⟩,⟨(R u45 Z2297 45),(R Z5749 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3237,Z6892,Z3237,Z3237⟩⟩,⟨⟨(R u8 Z792 8),(R Z4971 u103 103),Z7591,(R u8 Z792 8)⟩,⟨(R u93 Z1590 93),(R (R (R Z5395 u84 84) u103 103) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6044 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3495,Z6995,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3725,Z7154,(R u1 Z195 1)⟩,⟨Z1155,Z5108,Z7820,Z1155⟩,⟨Z1969,Z5535,Z1969,Z1969⟩,⟨Z2776,(R Z6324 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z472,(R Z4183 u126 126),Z7377,Z472⟩,⟨Z1342,(R Z5212 u100 100),Z1342,Z1342⟩,⟨Z2188,Z5658,Z2188,Z2188⟩,⟨Z2965,Z6544,Z2965,Z2965⟩⟩,⟨⟨Z595,(R (R Z4647 u103 103) u127 127),(R Z7486 u80 80),Z595⟩,⟨(R u29 Z1473 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R Z5774 u100 100),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6930,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z927,Z5007,Z7640,Z927⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5423 u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),Z6082,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,Z7024,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7076 u80 80),(R u65 Z26 65)⟩,⟨Z993,(R Z5045 u126 126),Z7690,Z993⟩,⟨(R Z1761 u100 100),Z5460,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3810,Z7206,(R Z294 u72 72)⟩,⟨Z1201,(R Z5140 u103 103),Z1201,Z1201⟩,⟨Z2032,Z5567,Z2032,Z2032⟩,⟨(R (R Z2839 u103 103) u127 127),Z6389,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z504,Z4336,(R Z7416 u80 80),Z504⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨Z2238,(R Z5696 u126 126),Z2238,Z2238⟩,⟨(R u60 Z3055 60),Z6616,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z696,Z4916,Z7529,Z696⟩,⟨Z1500,(R Z5352 u84 84),Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R (R Z5821 u103 103) u126 126),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3412,Z6953,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,Z7098,(R u65 Z67 65)⟩,⟨Z1095,(R Z5072 u127 127),Z7725,Z1095⟩,⟨Z1824,(R Z5480 u127 127),Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6198,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3877,Z7255,(R (R Z348 u72 72) u103 103)⟩,⟨Z1242,(R Z5163 u126 126),Z1242,Z1242⟩,⟨(R u45 Z2084 45),(R Z5606 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2858 64),Z6440,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z537,(R Z4475 u100 100),(R Z7442 u80 80),Z537⟩,⟨Z1410,(R (R Z5269 u100 100) u103 103),Z1410,Z1410⟩,⟨(R u60 Z2258 60),(R Z5728 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6692,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4947 u84 84),Z7559,(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5373 u84 84) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R Z5858 u126 126),Z2435,Z2435⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7130,(R u65 Z126 65)⟩,⟨Z1138,Z5090,Z7776,Z1138⟩,⟨Z1937,(R Z5519 u126 126),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6280,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u8 (R Z375 u4 4) 8),(R Z4119 u127 127),Z7312,(R u8 (R Z375 u4 4) 8)⟩,⟨Z1321,(R Z5194 u84 84),Z1321,Z1321⟩,⟨Z2160,(R Z5637 u127 127),Z2160,Z2160⟩,⟨(R Z2892 u128 128),Z6496,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z563,(R (R Z4587 u100 100) u127 127),(R Z7466 u80 80),Z563⟩,⟨(R u60 Z1432 60),Z5299,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),(R Z5756 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3268 64),Z6896,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4977 u126 126),Z7606,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z5403 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6052,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,Z7002,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3737,Z7160,(R u65 Z233 65)⟩,⟨Z1169,(R Z5113 u126 126),Z7835,Z1169⟩,⟨Z1974,(R Z5541 u127 127),Z1974,Z1974⟩,⟨(R Z2784 u126 126),(R Z6336 u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z481,Z4203,Z7395,Z481⟩,⟨Z1347,(R Z5220 u126 126),Z1347,Z1347⟩,⟨Z2199,(R (R Z5664 u100 100) u103 103),Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z6552,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u68 Z605 68),(R Z4668 u126 126),Z7493,(R u68 Z605 68)⟩,⟨(R u93 Z1484 93),(R (R Z5325 u84 84) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R (R Z5782 u100 100) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z6935 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z933 u84 84),(R Z5012 u100 100),Z7647,(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5429 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6090,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3543,Z7039,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,Z7082,Z35⟩,⟨Z1000,(R Z5050 u127 127),Z7697,Z1000⟩,⟨Z1788,(R (R Z5465 u100 100) u103 103),Z1788,Z1788⟩,⟨(R u49 Z2589 49),Z6148,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3818,Z7217,(R Z299 u72 72)⟩,⟨(R u8 Z1207 8),(R Z5146 u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2037 8),(R Z5575 u126 126),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2843,Z6408,Z2843,Z2843⟩⟩,⟨⟨Z509,Z4356,(R Z7425 u80 80),Z509⟩,⟨Z1386,Z5252,Z1386,Z1386⟩,⟨Z2242,(R Z5703 u126 126),Z2242,Z2242⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6636,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4922,Z7537,(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5358 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),(R (R Z5827 u103 103) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3422,Z6957,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,Z7110,(R u65 Z71 65)⟩,⟨Z1108,(R Z5076 u84 84),Z7733,Z1108⟩,⟨Z1832,(R Z5492 u126 126),Z1832,Z1832⟩,⟨(R u60 Z2646 60),Z6210,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z352 u103 103),Z3882,Z7263,(R Z352 u103 103)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5170 u103 103) u126 126),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),(R Z5610 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2870,Z6456,Z2870,Z2870⟩⟩,⟨⟨Z543,Z4519,(R Z7447 u80 80),Z543⟩,⟨Z1415,(R Z5277 u103 103),Z1415,Z1415⟩,⟨Z2269,Z5734,Z2269,Z2269⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6704,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z781,(R Z4958 u103 103),Z7571,Z781⟩,⟨(R u29 Z1565 29),(R (R Z5377 u84 84) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2457,(R Z5865 u127 127),Z2457,Z2457⟩,⟨Z3463,Z6983,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,Z7139,(R u65 Z130 65)⟩,⟨Z1144,Z5097,Z7784,Z1144⟩,⟨Z1945,Z5523,Z1945,Z1945⟩,⟨Z2748,(R Z6302 u80 80),Z2748,Z2748⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z4147,Z7325,(R u8 (R Z379 u4 4) 8)⟩,⟨Z1328,(R (R Z5200 u84 84) u103 103),Z1328,Z1328⟩,⟨Z2177,(R Z5646 u127 127),Z2177,Z2177⟩,⟨(R u113 Z2933 113),Z6512,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z569,Z4608,(R Z7471 u80 80),Z569⟩,⟨Z1445,(R Z5306 u127 127),Z1445,Z1445⟩,⟨(R u109 Z2315 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3272 64),(R Z6902 u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4989 u126 126),Z7621,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1626 64),(R (R Z5410 u84 84) u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2512 113),Z6064,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3509,Z7007,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z256,Z3756,Z7168,Z256⟩,⟨Z1180,Z5120,Z7846,Z1180⟩,⟨Z1984,(R Z5545 u100 100),Z1984,Z1984⟩,⟨Z2795,(R Z6343 u80 80),Z2795,Z2795⟩⟩,⟨⟨Z488,Z4219,(R Z7401 u80 80),Z488⟩,⟨Z1353,(R Z5225 u100 100),Z1353,Z1353⟩,⟨Z2209,(R (R Z5671 u100 100) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3005 60),Z6564,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4701 u126 126),Z7504,(R Z614 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5330 u84 84) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R Z5790 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,(R Z6939 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z945,(R (R Z5020 u100 100) u127 127),Z7657,Z945⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6108,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3568,Z7056,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7068 u80 80),(R u65 Z19 65)⟩,⟨Z980,(R Z5029 u103 103),Z7669,Z980⟩,⟨Z1734,(R Z5452 u126 126),Z1734,Z1734⟩,⟨(R u113 Z2554 113),Z6118,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3763,(R Z7193 u80 80),Z267⟩,⟨Z1194,Z5129,Z1194,Z1194⟩,⟨Z1998,Z5555,Z1998,Z1998⟩,⟨Z2810,Z6354,Z2810,Z2810⟩⟩,⟨⟨Z497,(R Z4254 u84 84),(R Z7406 u80 80),Z497⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2215,(R Z5682 u103 103),Z2215,Z2215⟩,⟨(R (R Z3047 u124 124) u127 127),Z6584,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4904,Z7513,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5336 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z5805 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,Z6946,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7087,(R u1 Z44 1)⟩,⟨(R Z1013 u4 4),Z5058,Z7710,(R Z1013 u4 4)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5471 u100 100) u126 126),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2604 113),Z6156,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z314,Z3830,Z7239,Z314⟩,⟨(R u8 Z1217 8),(R Z5151 u100 100),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2050 8),(R Z5583 u127 127),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2850,Z6424,Z2850,Z2850⟩⟩,⟨⟨Z519,Z4388,(R Z7431 u80 80),Z519⟩,⟨Z1395,(R Z5260 u103 103),Z1395,Z1395⟩,⟨Z2249,(R (R Z5716 u100 100) u127 127),Z2249,Z2249⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6658,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z746,Z4932,Z7543,Z746⟩,⟨(R u93 Z1527 93),(R Z5364 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R Z5841 u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,Z6965,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,Z7120,(R u1 Z103 1)⟩,⟨Z1118,(R Z5081 u84 84),Z7748,Z1118⟩,⟨(R u109 Z1905 109),(R Z5502 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6248,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u8 Z362 8),Z3946,(R Z7297 u80 80),(R u8 Z362 8)⟩,⟨(R u93 Z1286 93),(R Z5181 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R (R Z5616 u100 100) u127 127),Z2150,Z2150⟩,⟨Z2879,Z6472,Z2879,Z2879⟩⟩,⟨⟨Z548,(R Z4548 u126 126),(R Z7454 u80 80),Z548⟩,⟨(R u60 Z1422 60),(R Z5287 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2291 u124 124),(R Z5745 u126 126),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 Z3171 64),Z6889,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u8 Z788 8),(R Z4965 u127 127),Z7586,(R u8 Z788 8)⟩,⟨(R u93 Z1580 93),(R Z5385 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6034,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3489,Z6992,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u84 84) u100 100),Z3721,Z7149,(R (R (R (R u68 Z192 68) u72 72) u84 84) u100 100)⟩,⟨Z1149,Z5104,Z7810,Z1149⟩,⟨Z1963,(R Z5531 u127 127),Z1963,Z1963⟩,⟨Z2760,(R Z6314 u80 80),Z2760,Z2760⟩⟩,⟨⟨Z455,Z4163,Z7359,Z455⟩,⟨Z1335,(R (R Z5207 u84 84) u127 127),Z1335,Z1335⟩,⟨Z2185,(R Z5655 u103 103),Z2185,Z2185⟩,⟨(R u60 Z2958 60),Z6533,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4635 u103 103),(R Z7481 u80 80),(R Z591 u4 4)⟩,⟨(R u29 Z1468 29),(R Z5316 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z5770 u100 100),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6922,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z906,Z4997,Z7635,Z906⟩,⟨(R Z1654 u128 128),Z5420,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2522,Z6078,Z2522,Z2522⟩,⟨Z3530,Z7019,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7073 u80 80),(R u65 Z23 65)⟩,⟨Z988,(R (R Z5035 u103 103) u127 127),Z7685,Z988⟩,⟨Z1755,(R Z5456 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2558 113),Z6128,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z291,Z3773,(R Z7200 u80 80),Z291⟩,⟨Z1198,(R Z5136 u126 126),Z1198,Z1198⟩,⟨Z2002,(R Z5562 u103 103),Z2002,Z2002⟩,⟨(R Z2836 u103 103),Z6372,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z501,Z4314,(R Z7411 u80 80),Z501⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2235,(R Z5691 u126 126),Z2235,Z2235⟩,⟨(R Z3051 u127 127),Z6604,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z692,(R Z4911 u100 100),Z7522,Z692⟩,⟨(R u93 Z1497 93),(R Z5345 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z5812 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,Z6950,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,Z7092,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1070 93),Z5066,Z7719,(R u93 Z1070 93)⟩,⟨Z1820,Z5475,Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6184,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,Z3868,Z7248,Z340⟩,⟨Z1229,(R Z5157 u103 103),Z1229,Z1229⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5597 u127 127),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u64 Z2855 64),Z6432,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z534,(R Z4463 u126 126),(R Z7437 u80 80),Z534⟩,⟨Z1407,(R Z5266 u126 126),Z1407,Z1407⟩,⟨(R u60 Z2254 60),(R Z5724 u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3068 60),Z6674,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4940 u84 84),Z7549,(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5369 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R (R Z5852 u126 126) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,Z7126,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1133,(R (R Z5086 u84 84) u126 126),Z7757,Z1133⟩,⟨Z1931,(R Z5511 u100 100),Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z6264,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z369 8),Z4087,(R Z7304 u80 80),(R u8 Z369 8)⟩,⟨Z1307,(R Z5189 u127 127),Z1307,Z1307⟩,⟨Z2157,Z5632,Z2157,Z2157⟩,⟨Z2889,Z6480,Z2889,Z2889⟩⟩,⟨⟨Z557,(R (R Z4559 u100 100) u103 103),(R Z7459 u80 80),Z557⟩,⟨(R u60 Z1428 60),Z5293,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2298 45),(R (R Z5752 u126 126) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6893,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u8 Z794 8),Z4972,Z7598,(R u8 Z794 8)⟩,⟨(R u93 Z1591 93),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6046,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,Z6996,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3726,Z7155,(R u65 Z221 65)⟩,⟨Z1158,Z5109,Z7821,Z1158⟩,⟨Z1971,Z5537,Z1971,Z1971⟩,⟨(R Z2781 u126 126),(R Z6326 u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z475,(R Z4187 u127 127),Z7381,Z475⟩,⟨Z1344,Z5213,Z1344,Z1344⟩,⟨Z2189,(R Z5661 u126 126),Z2189,Z2189⟩,⟨(R (R Z2993 u124 124) u126 126),Z6546,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4648 u103 103) u127 127),Z7489,(R u68 Z599 68)⟩,⟨(R u29 Z1476 29),(R Z5321 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R (R Z5777 u100 100) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6932 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z930 u84 84),Z5008,Z7643,(R Z930 u84 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5425,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2526 49),Z6084,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,Z7028,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7077 u80 80),(R u65 Z27 65)⟩,⟨Z994,(R Z5046 u127 127),Z7691,Z994⟩,⟨(R Z1762 u100 100),(R Z5462 u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2579 49),Z6140,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3811,Z7207,(R Z295 u72 72)⟩,⟨Z1202,Z5141,Z1202,Z1202⟩,⟨Z2033,(R Z5570 u126 126),Z2033,Z2033⟩,⟨Z2840,Z6392,Z2840,Z2840⟩⟩,⟨⟨Z506,(R Z4338 u103 103),(R Z7417 u80 80),Z506⟩,⟨Z1381,(R Z5245 u126 126),Z1381,Z1381⟩,⟨Z2239,(R Z5697 u127 127),Z2239,Z2239⟩,⟨(R u60 Z3056 60),Z6620,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4917,Z7531,(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5353 u84 84) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),(R (R Z5822 u103 103) u127 127),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,Z6954,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,Z7100,(R u65 Z68 65)⟩,⟨Z1096,(R Z5073 u84 84),Z7727,Z1096⟩,⟨Z1826,(R Z5483 u103 103),Z1826,Z1826⟩,⟨Z2626,Z6202,Z2626,Z2626⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3879,Z7258,(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5164 u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),(R Z5607 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2859,Z6444,Z2859,Z2859⟩⟩,⟨⟨Z539,(R Z4507 u126 126),(R Z7444 u80 80),Z539⟩,⟨Z1411,(R Z5273 u100 100),Z1411,Z1411⟩,⟨(R u60 Z2261 60),(R (R Z5730 u103 103) u126 126),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3072 60),Z6696,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z776,(R (R Z4950 u84 84) u126 126),Z7564,Z776⟩,⟨(R u29 Z1556 29),(R (R (R Z5374 u84 84) u100 100) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2449 64),(R Z5859 u127 127),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3458,Z6979,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,Z7131,(R u65 Z127 65)⟩,⟨Z1140,(R Z5092 u100 100),Z7778,Z1140⟩,⟨Z1940,(R Z5520 u127 127),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6284,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z4123,Z7313,(R u8 (R Z376 u4 4) 8)⟩,⟨Z1322,(R Z5196 u84 84),Z1322,Z1322⟩,⟨Z2162,(R Z5641 u126 126),Z2162,Z2162⟩,⟨Z2893,Z6500,Z2893,Z2893⟩⟩,⟨⟨Z565,(R Z4591 u103 103),(R Z7468 u80 80),Z565⟩,⟨(R u60 Z1433 60),(R Z5301 u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2312 45),(R Z5757 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6897,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4978 u127 127),Z7612,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1623,(R Z5404 u84 84),Z1623,Z1623⟩,⟨(R u113 Z2509 113),Z6054,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7003,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z244,Z3738,Z7161,Z244⟩,⟨Z1170,(R Z5114 u127 127),Z7838,Z1170⟩,⟨Z1975,(R Z5542 u100 100),Z1975,Z1975⟩,⟨(R Z2785 u126 126),(R Z6340 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z483,Z4207,(R Z7398 u80 80),Z483⟩,⟨Z1348,(R Z5221 u127 127),Z1348,Z1348⟩,⟨Z2204,(R Z5666 u100 100),Z2204,Z2204⟩,⟨(R (R Z2998 u124 124) u126 126),Z6554,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z606 68),(R Z4671 u127 127),Z7495,(R u68 Z606 68)⟩,⟨(R u93 Z1485 93),(R (R Z5326 u84 84) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R (R Z5784 u100 100) u126 126),Z2329,Z2329⟩,⟨Z3319,(R Z6936 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z934,(R (R Z5013 u100 100) u103 103),Z7653,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6091,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3563,(R Z7053 u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3633,Z7083,(R u1 Z40 1)⟩,⟨Z1002,(R Z5052 u126 126),Z7698,Z1002⟩,⟨Z1789,(R Z5466 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6150,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3821,Z7218,Z300⟩,⟨(R u8 Z1209 8),(R Z5147 u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2039 8),(R Z5576 u127 127),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2844,Z6410,Z2844,Z2844⟩⟩,⟨⟨Z510,(R Z4363 u126 126),(R Z7426 u80 80),Z510⟩,⟨Z1389,Z5253,Z1389,Z1389⟩,⟨Z2244,(R Z5704 u127 127),Z2244,Z2244⟩,⟨(R u60 Z3060 60),Z6640,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z722,Z4923,Z7539,Z722⟩,⟨(R u29 Z1507 29),(R Z5359 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),(R (R Z5830 u103 103) u126 126),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3424,Z6959,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7111,Z88⟩,⟨Z1111,(R Z5077 u84 84),Z7735,Z1111⟩,⟨Z1835,Z5494,Z1835,Z1835⟩,⟨Z2647,Z6212,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z355 8),Z3883,Z7276,(R u8 Z355 8)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5171 u103 103) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),(R Z5611 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2872,Z6460,Z2872,Z2872⟩⟩,⟨⟨Z544,(R Z4523 u103 103),(R Z7449 u80 80),Z544⟩,⟨Z1416,Z5280,Z1416,Z1416⟩,⟨Z2272,(R Z5736 u126 126),Z2272,Z2272⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6884,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u8 Z782 8),Z4959,Z7572,(R u8 Z782 8)⟩,⟨(R u29 Z1566 29),(R (R Z5378 u84 84) u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2466,(R (R Z5868 u126 126) u127 127),Z2466,Z2466⟩,⟨Z3464,Z6984,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z3715,Z7142,(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1145,(R Z5100 u126 126),Z7785,Z1145⟩,⟨Z1946,(R Z5524 u103 103),Z1946,Z1946⟩,⟨Z2754,(R Z6304 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),(R Z4151 u100 100),Z7330,(R u1 Z408 1)⟩,⟨Z1329,(R Z5202 u84 84),Z1329,Z1329⟩,⟨Z2178,(R Z5648 u126 126),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z6516,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z578,(R Z4615 u126 126),(R Z7472 u80 80),Z578⟩,⟨Z1451,(R Z5308 u126 126),Z1451,Z1451⟩,⟨(R u109 Z2316 109),(R (R Z5764 u100 100) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3273 64),Z6905,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4990 u127 127),Z7625,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1627,(R (R Z5411 u84 84) u127 127),Z1627,Z1627⟩,⟨(R u113 Z2514 113),Z6066,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3510,Z7013,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z257,Z3758,Z7170,Z257⟩,⟨Z1181,Z5122,Z1181,Z1181⟩,⟨Z1987,(R Z5547 u100 100),Z1987,Z1987⟩,⟨Z2796,(R Z6344 u80 80),Z2796,Z2796⟩⟩,⟨⟨Z489,(R Z4223 u103 103),(R Z7402 u80 80),Z489⟩,⟨Z1354,Z5226,Z1354,Z1354⟩,⟨Z2210,Z5674,Z2210,Z2210⟩,⟨(R u60 Z3006 60),Z6572,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4703 u126 126),Z7505,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5331 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R Z5791 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,(R Z6940 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z959,(R Z5021 u103 103),Z7658,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6110 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3570,Z7059,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27909 ok27909)
