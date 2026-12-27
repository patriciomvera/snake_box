import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s25830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 7231952430489609371686) (lf 57349)) (node (lf 8412526037914533249156) (lf 8264952076524132401176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 139650057355316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 138004682096728) (lf 16040927463) (lf 16040927463))) (node (node (lf 4899151881) (lf 954870333587488792) (lf 1098986069003272260) (lf 4899151881)) (node (lf 95119232770189) (lf 7822338307344378200092) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 13422690376) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144045712696983726) (lf 9002893888271801679880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 7516831774) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 1071941932593037320) (lf 122609976533143) (lf 122609976533143)) (node (lf 9335178535360133824700) (lf 108861181181966) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825410057) (lf 639043) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 105564659515436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 16845684774) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 101165136543766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3195245) (lf 134152767569976) (lf 1597579)) (node (lf 8486322021408760414342) (lf 117657945423896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 117659958689846) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 6789041405042750504968) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 900805692213452828) (lf 1099005860212703320) (lf 9597722763)) (node (lf 855780147877691534) (lf 783718697226534942) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1835212) (lf 1144031961552699470) (lf 1835212) (lf 1835212)) (node (lf 9224480056519836713138) (lf 8781289767206029213708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 107214463942708) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 1144052852273938462) (lf 35737953558581) (lf 35737953558581)) (node (lf 103971162662587912732344344) (lf 1044920335231418382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70927023743073) (lf 8560172033800502018062) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 253979) (lf 123156241973344) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 139649520484396) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 12349300792) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 1071939182068957206) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 140750776959046) (lf 11074084997)) (node (lf 101716168335497) (lf 6346436651858344083484) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 954868679756595264) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 90169080578056) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 94568939094046) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 864786790262095902) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 123159664394326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975031351) (lf 7231952416195958210572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371475) (lf 105560633008192) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703129) (lf 864783494948585512) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 1044920335634071572) (lf 2056415) (lf 2056415)) (node (lf 3195139) (lf 9445804900524521013262) (lf 3195139) (lf 3195139))) (node (node (lf 2080612377) (lf 17046986878) (lf 2080612377) (lf 2080612377)) (node (lf 8523341855) (lf 963865983540903982) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 16510050422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 134151425392676) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 734172511369134104) (lf 140753863966836) (lf 4764917767)) (node (lf 11745468587) (lf 9371729701549977747484) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9371954901322555981888) (lf 15772262603) (lf 15772262603)) (node (lf 1067481769849749676) (lf 108860778528776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11678113930) (lf 7516741662) (lf 11678113930) (lf 11678113930)) (node (lf 134702859460757) (lf 918839882200645662) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653250196) (lf 1269883) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072827) (lf 7305586271203111387150) (lf 2072827) (lf 2072827))) (node (node (lf 963870386017198214) (lf 1135017070347386952) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178124558540946620442) (lf 11275206696) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 1071941933532561430) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 8560117993903508357140) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 1143997876691779608) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 7379517383576880857140) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933)) (node (lf 3457359) (lf 1044925280483475492) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 7305793449980110340134) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8265006119719660945432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 109963377180726) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 1130538761970434152) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 1134990677303123992) (lf 9076843027138708570180) (lf 110511187370119)) (node (lf 1062952877763674276) (lf 85769423798300) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832738445) (lf 116561923440716) (lf 14832738445) (lf 14832738445)) (node (lf 70926084186217) (lf 9076689871766028861448) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46732801187861) (lf 94568939372588) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 963886874261880862) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1153059502443986952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457101795695841518534718) (lf 130851414065166) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84122774184073) (lf 139646433083459) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 891803996086911014) (lf 15101321431) (lf 15101321431)) (node (lf 3260711) (lf 134150485868566) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3457393) (lf 127556503011396) (lf 872488965)) (node (lf 22542605918217) (lf 1134990677303492632) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 9371954895824997842998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474212521) (lf 8559928836122088685576) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624500363) (lf 107212853329948) (lf 9003083094431732973676) (lf 13624500363)) (node (lf 1071961176664227982) (lf 92364211552286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 917582) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 7231862344203410636812) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136348821) (lf 963877534855512118) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772715033) (lf 7084333443002902364200) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691792317210304249880) (lf 1071934784895041550) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 70926889525313) (lf 891790797451083790) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 819750794927980590) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 13288824902) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 7231871364596804927524) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 16375513176) (lf 13221601413)) (node (lf 128105521160357) (lf 7527028272577902870556) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 1135012667535769664) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 738665111585325064) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 105564055535646) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 95665028186142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 139652339056726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310323383) (lf 7305793435686459179020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 84023517546404981246148614) (lf 1135012670153392192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 109962437656616) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 747682760361295894) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 8560027921910960783380) (lf 3318163) (lf 3318163))) (node (node (lf 4362330137) (lf 1144052856904466556) (lf 4362330137) (lf 4362330137)) (node (lf 12819292335) (lf 1144009971320078382) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 7305739405685070168100) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 107212584501272) (lf 9002893914660080746552) (lf 11208302727)) (node (lf 15772016811) (lf 7822239228152575868956) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 138551351017536) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 130851011411976) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 122893) (lf 1597470) (lf 122893) (lf 122893)) (node (lf 9002857885867424759956) (lf 1135012667535654942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1130494775062216712) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072701) (lf 7231862345302922264590) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 954875276826345539) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 7822203208151649861676) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 747687708499165220) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 8560181044298291658772) (lf 3277079) (lf 3277079))) (node (node (lf 1466531) (lf 92369177608216) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9371810779537410097204) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 108862053744710) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 9003074047650059616292) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8781541983078813581350) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 112160387203096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 1153059509825962102) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 107212852936732) (lf 1098987168514900038) (lf 110512261243017)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1107960283043397640) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 11543273516) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 15033171998) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 698140415144149006) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099734106334) (lf 7231952417295469838350) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 828746454143238280) (lf 14227767363) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107765) (lf 11543363628) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1044926383417786406) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 8560117995003019984918) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3195253) (lf 135253084520516) (lf 1409392645)) (node (lf 57727112241161) (lf 756690501989810204) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 139650191573046) (lf 48933166964805) (lf 48933166964805)) (node (lf 1049465172316979368) (lf 81372987424776) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3020136461) (lf 107212853608476) (lf 3020136461) (lf 3020136461)) (node (lf 12282405043) (lf 1144006672784883742) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1144052852273938510) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 7305658327697637818380) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822230218758660702340) (lf 1144014369366499382) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511025036863824265240) (lf 7822230227550390878248) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761883) (lf 738675560972320788) (lf 761883) (lf 761883)) (node (lf 141304359002305) (lf 1071934784022446094) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 121506572181645) (lf 1597552) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 864786791201767470) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 15570526312) (lf 1990887) (lf 1990887)) (node (lf 3375425) (lf 8707610890496253411364) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3359103) (lf 130857453863016) (lf 1105927)) (node (lf 1044936279962468516) (lf 92369446043676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147913) (lf 954868681635692608) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 6789149491433807593480) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 109955995164702) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 1008905279020367902) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 138553498501216) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280365750) (lf 8560181039900245147660) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100615582834823) (lf 918844280247222339) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 112161460944936) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1130504671606538262) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 107762072190996) (lf 3514795) (lf 3514795))) (node (node (lf 237593) (lf 85772107743256) (lf 237593) (lf 237593)) (node (lf 1581121) (lf 9371909855430677545006) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549)) (node (lf 3375437) (lf 7305793448880598712356) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 819738699561877528) (lf 8781541992974418231352) (lf 13355835527)) (node (lf 24741897609229) (lf 864776895597117468) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153092) (lf 109958679609416) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826438094895) (lf 7231952413996934955016) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1543675923) (lf 139646432993310) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1135017065582231582) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 882790748243132424) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672121417788) (lf 91268994875406) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48929945346057) (lf 13690830915) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564827) (lf 98967589650476) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 16845668388) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 9076843000750429503508) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414891845003001860) (lf 9297933715856727310360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 954862082686828596) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 1130533262130511942) (lf 7986815079) (lf 7986815079)) (node (lf 3408215) (lf 108862791794726) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 108863999754296) (lf 1335431)) (node (lf 100617059360903) (lf 1143997876692172824) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 12214452278) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 5534662808028219293704) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793297612932) (lf 819740898585133084) (lf 9003056051943247773766) (lf 7379454317793297612932)) (node (lf 11142328850567594852366) (lf 1144000075715706908) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339945998) (lf 9372081008709192351820) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 78074720927756) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 1008901984982138926) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 138546787516446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 16845488142) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105473) (lf 8781478919489890746382) (lf 2105473) (lf 2105473))) (node (node (lf 101165338640520) (lf 14362001475) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559221) (lf 123156845821996) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 1130534359494672422) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457327) (lf 891795195497594902) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3309943) (lf 129755660517446) (lf 4630683653)) (node (lf 57728185999369) (lf 85769423405084) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 918839884616663104) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 675614716802023432) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 1134992876326379548) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 1008900880973791262) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 14227996756) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 127552744914956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 17044108140563) (lf 107215269249088) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288719529) (lf 819747498674798632) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810643) (lf 16845537300) (lf 1810643) (lf 1810643)) (node (lf 141304291885248) (lf 8781713106670514438158) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 990895282651873420) (lf 139646433361987) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228309023) (lf 900815588220796974) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 15973179502) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 11006574628) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 3473791) (lf 134156257230956) (lf 1543626759)) (node (lf 1044936279962452104) (lf 783712102304301084) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012041) (lf 117660629778496) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590605) (lf 8707610875103090622472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43433863667727) (lf 13086867486) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973625493) (lf 1008906378532012062) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 17046683760) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372058511608756486326) (lf 9445804899425009385484) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 819738705199775878) (lf 963880284506996808) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516147) (lf 116559507521576) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 85222218203158) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 134150351650836) (lf 3211529) (lf 3211529))) (node (node (lf 794649) (lf 1008889885857398808) (lf 794649) (lf 794649)) (node (lf 141300197728441) (lf 11677859886) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 107762542116932) (lf 16443580645) (lf 16443580645)) (node (lf 3490125) (lf 891802892078989348) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7305658333200028598407) (lf 900809545872900120) (lf 8781713129760258621496) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 900805692616146972) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12249124504285601103884) (lf 7896161336625625464904) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1144045712696983726) (lf 8707691939896383438856) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 900812295390167080) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 13690830878) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 137997836812296) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653501) (lf 747675609374965774) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972893717) (lf 1144026468625399884) (lf 5972893717) (lf 5972893717)) (node (lf 2056371) (lf 9297978762848117375020) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 90170356072484) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 738672808166719510) (lf 3522847) (lf 3522847))) (node (node (lf 125906229502117) (lf 783709905562746904) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 123157382692916) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 1130538759688732742) (lf 7449927719) (lf 7449927719)) (node (lf 3277145) (lf 130853024677926) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 7305739406784581795878) (lf 155653)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 105565330604086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 138005219033176) (lf 16577798375) (lf 16577798375))) (node (node (lf 4899282953) (lf 10939990040) (lf 1107993268392230980) (lf 4899282953)) (node (lf 130303739125901) (lf 918820093407363100) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832738501) (lf 1144024264971518024) (lf 14832738501) (lf 14832738501)) (node (lf 62129856946281) (lf 891787498916200456) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 900814494413422636) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505339063) (lf 639006) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 9530179598) (lf 2089087) (lf 2089087))) (node (node (lf 5972893705) (lf 1597518) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 9298023798844391161900) (lf 1548349) (lf 1548349)) (node (lf 8523604047) (lf 1130504672680280102) (lf 8523604047) (lf 8523604047)) (node (lf 3326245) (lf 107762206408726) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3285391) (lf 135252279214136) (lf 1335443)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 9371909859828724056118) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960348811304) (lf 7231763262812585050120) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476770955) (lf 918820090991370268) (lf 1108013059601662040) (lf 11476770955)) (node (lf 1071961176664260774) (lf 819747494782369822) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1835208) (lf 15033172046) (lf 1835208) (lf 1835208)) (node (lf 2007157) (lf 82472767504396) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 12080930868) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813353) (lf 7527046293573482151976) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210438565912) (lf 1130533258372415502) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 70927023743041) (lf 8707745986390446866446) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1286299) (lf 123158389456992) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 8264952088618760306734) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 16845832248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 9076843001849941131286) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 15570108504) (lf 13221568645)) (node (lf 128105521160359) (lf 6641584557038233780252) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745161) (lf 1008911876090347584) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 6789140484234552836104) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552966797) (lf 95668450738206) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 95662746484766) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 14362214486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13798700558169410289718) (lf 7305739392490930634764) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 12886237248) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973658265) (lf 105564391079976) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 3219847) (lf 90169885884436) (lf 3219847) (lf 3219847))) (node (node (lf 253981) (lf 17046683715) (lf 253981) (lf 253981)) (node (lf 12953575607) (lf 1008901980485697582) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 16846340214) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 135250937036836) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 702645109250031640) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 11611234443) (lf 8264952078723155656732) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 12885819456) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930401964) (lf 9127526408) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11678113926) (lf 13087146014) (lf 11678113926) (lf 11678113926)) (node (lf 134702322458773) (lf 105558351282206) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 9076473702282449567758) (lf 2089211) (lf 2089211))) (node (node (lf 963870385950048390) (lf 1144024264971190339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1134999473396514856) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 8560172037099036901396) (lf 3195157) (lf 3195157))) (node (node (lf 1351843) (lf 6641584554839210524696) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 8264961099116549947444) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901)) (node (lf 3490127) (lf 1107975676206186532) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 8560172046994641551398) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 105563317338136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 9298059833138968330294) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 1130534364192292972) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261111943) (lf 1144003925751349272) (lf 1044943972181147718) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 10469621788) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15906480269) (lf 117661435084876) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200723052) (lf 1044909887320686600) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83418980840616371656237074) (lf 94568939651116) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135801968418983) (lf 14227767326) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108003719927611542) (lf 10403020812) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358953199) (lf 134149948997646) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101715094462613) (lf 139651063988302) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 7896125292435443646508) (lf 8389140541) (lf 8389140541)) (node (lf 17114603743) (lf 1130512369261789222) (lf 17114603743) (lf 17114603743)) (node (lf 3309863) (lf 135249997512726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 129755526299716) (lf 1409359877)) (node (lf 57727112241189) (lf 1143997876692451352) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 12214730806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 8707502788712033533960) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7453250302387237781643) (lf 954870333855924252) (lf 9445804952201567518828) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1008898681950502942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 138546787516494) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 738667310608580620) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6641530511650192507012) (lf 12215148598) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 8264925063722461151272) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 1130534357884059662) (lf 778333) (lf 778333)) (node (lf 70926889394241) (lf 8560181040999756775438) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1946329101) (lf 1144037461594194016) (lf 1946329101) (lf 1946329101)) (node (lf 16980091037) (lf 7896026214343152943150) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 16845946950) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 7305658340891777351716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 16509747288) (lf 11074183301)) (node (lf 128104447385737) (lf 7822176177757792567324) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 1144019866924728384) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 8560027915313891016712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453707914) (lf 105557613084702) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025196665124454420) (lf 11677319198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 15033303136) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310192311) (lf 882782498684698636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517546408279848181766) (lf 1135012667535679552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 833265998702641304) (lf 9298059825442386935848) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056395) (lf 1130494776001740822) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935))) (node (node (lf 532511) (lf 702645106767003672) (lf 532511) (lf 532511)) (node (lf 17114325175) (lf 8265096203806836424750) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 138001058037816) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 828752497295687716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 774708756306296856) (lf 891813887195267128) (lf 13355786375)) (node (lf 15771984011) (lf 8264961085922410414108) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710789) (lf 139650862661696) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 134149546344456) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 122889) (lf 138546787147806) (lf 122889) (lf 122889)) (node (lf 9002839869819446395028) (lf 1144019866924613662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 10402988040) (lf 48934106488855) (lf 48934106488855)) (node (lf 114852675792889672658419804) (lf 7305649321597894688782) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48929945346069) (lf 963882476215304259) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 95669054717996) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 11006148635) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 9002902902068126203924) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 8264916047727113371672) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 918833287546896436) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 138001997561926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424597) (lf 9445831934216913190948) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 9002902911963730853926) (lf 1597573)) (node (lf 100617059377319) (lf 1008889885857792024) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 112162400469046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 76974940848136) (lf 15503777959) (lf 15503777959))) (node (node (lf 756688309476966532) (lf 756694358065217564) (lf 1107994367903858758) (lf 756688309476966532)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 13691125836) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913395) (lf 9003056017858387312648) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 1135001675037114412) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 1135030259721961502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 738675560569667598) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445881521099733975230) (lf 7305739393590442262542) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84122707067016) (lf 14228676692) (lf 84122707067016) (lf 84122707067016)) (node (lf 4094009373) (lf 116559775957036) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695256) (lf 1130531060959739942) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 140750642741316) (lf 2483134469)) (node (lf 31338833158153) (lf 864776894657314844) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541313192) (lf 6124994647185017716744) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5167620109) (lf 10940022812) (lf 5167620109) (lf 5167620109)) (node (lf 12148170899) (lf 918828887084204062) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 117661971955796) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 101164465455116) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957683957892) (lf 918839882200670272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11511056563710483300376) (lf 8264952085320225423400) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 778315) (lf 747682760227078164) (lf 778315) (lf 778315)) (node (lf 141304358772929) (lf 1107963581578280974) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 846763051944411276) (lf 138549404860528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 105564793733166) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547)) (node (lf 3408193) (lf 101166076067876) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 134155988795496) (lf 1543577607)) (node (lf 1044928033423917192) (lf 7527046286976412385308) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15638012101) (lf 116561118134336) (lf 15638012101) (lf 15638012101)) (node (lf 110016382146554406048989228) (lf 7231871349203642138632) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154370575) (lf 112155286855710) (lf 3154370575) (lf 3154370575)) (node (lf 99517816152213) (lf 12080021534) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 139653010145376) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144050111280234678) (lf 1044912086343942156) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118207768879239) (lf 918844288233209928) (lf 118207768879239) (lf 118207768879239)) (node (lf 499755) (lf 9298077839840896450600) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 108861583835156) (lf 3547567) (lf 3547567))) (node (node (lf 532509) (lf 783709901133430808) (lf 532509) (lf 532509)) (node (lf 8657575993) (lf 123156980039726) (lf 8657575993) (lf 8657575993)) (node (lf 7852564517) (lf 1130538758749208632) (lf 7852564517) (lf 7852564517)) (node (lf 3391821) (lf 882795692824231972) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 864780748853870616) (lf 9002902921859335503928) (lf 11208417415)) (node (lf 59926403964965) (lf 864776897878818844) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249052438445024641036) (lf 13422411848) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773485231) (lf 7305739390291907379208) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 139651063988254) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 963882476215304222) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1130511267736879112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852565098911132447113276) (lf 6789149494732342476814) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48932092846103) (lf 1135019267223158860) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056383) (lf 9297969755648862617644) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 882795697320525860) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 9445840932620074926100) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044026257412) (lf 9371720692151699734552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 12080234548) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 1071965573368102982) (lf 7047274567) (lf 7047274567)) (node (lf 3473751) (lf 11140792358) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 12348751928) (lf 1597575)) (node (lf 6715398561535624495238) (lf 7896161310237346398232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 1135007169977630774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 6051171642093026263048) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900812294652502150) (lf 864776894858919964) (lf 9076843028238220197958) (lf 900812294652502150)) (node (lf 11142328850567594819598) (lf 138548935098396) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920488879339913230) (lf 14227767374) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 7231763265011608305676) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 11678277678) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 139646433361950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 882790748645785614) (lf 48933972287513) (lf 48933972287513)) (node (lf 70927023841393) (lf 9076626824669780443150) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 101165338624136) (lf 14362894422) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559213) (lf 9298167914032467279916) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1107976778201088038) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 8560181045397803286550) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3342711) (lf 130855172161606) (lf 4630814725)) (node (lf 101716168335525) (lf 10469228572) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 8781325793804024987656) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 1135014318951071772) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 94565516541982) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1135023662652325972) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298262528114529304756) (lf 129751768203276) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30238650343447) (lf 954868679756505152) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 100066832859176) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056413) (lf 1130504671472320532) (lf 2056413) (lf 2056413)) (node (lf 1157564759124213952) (lf 9003074035555431710734) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8117414155484147122316) (lf 16912769148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341879) (lf 900815590502498350) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 16846274670) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 127554355527716) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 140753327095916) (lf 2617368583)) (node (lf 1400875) (lf 7822203199355556839452) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 1008911877164236864) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 9002758780282980319240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95667109314694) (lf 117653516083230) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025317) (lf 12214255646) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 1144052852273938544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 6124994650483552600078) (lf 2056315) (lf 2056315))) (node (node (lf 963853893275631750) (lf 13422362691) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516139) (lf 117659019165736) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 137998776336406) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 7231952420594004721684) (lf 3260681) (lf 3260681))) (node (node (lf 794689) (lf 83570400149528) (lf 794689) (lf 794689)) (node (lf 106115624304824) (lf 138550143057966) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 138001863344196) (lf 15638241477) (lf 15638241477)) (node (lf 3539277) (lf 8560181053094384680996) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 918817891968114712) (lf 891820484265033796) (lf 1122313)) (node (lf 11068532857727317475340) (lf 109961632350236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980293) (lf 116561655005256) (lf 13758980293) (lf 13758980293)) (node (lf 131407344877742) (lf 7305793433487435923464) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 900827139132686376) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1135019264605519902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1044920334828765192) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 8781397854696597929998) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759285257) (lf 116553870327875) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 7527136367765052981292) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 1044925283906158628) (lf 8523620447) (lf 8523620447)) (node (lf 3178789) (lf 9076536757075279380502) (lf 3178789) (lf 3178789))) (node (node (lf 6641602578041397330052) (lf 95667712540696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734143692805) (lf 12080513076) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986798663) (lf 127553751547992) (lf 7986798663) (lf 7986798663)) (node (lf 3293529) (lf 134151559610406) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155655) (lf 3473755) (lf 8560118003799113007142) (lf 155655)) (node (lf 1368103) (lf 819738702581776408) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 900819986267308086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 140754333728856) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869319544422404) (lf 10201096216) (lf 1153029265337024580) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 112160655638556) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480325) (lf 138551887888456) (lf 15906480325) (lf 15906480325)) (node (lf 70926084202605) (lf 8560181037701221892104) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46731190542357) (lf 918828892922937388) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 138546787237918) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 1130537656016338952) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138711704186634616894) (lf 127552879132686) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 5973155865) (lf 138546787237955) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 9371810775139363586092) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 882796796832153638) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 108861718052886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 108864805060676) (lf 7158066364012550996100)) (node (lf 1384489) (lf 9371954879332323426328) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 123157516910646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282160193960214593576) (lf 7305550239107557474312) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624254603) (lf 918841536836894748) (lf 1071986461069115480) (lf 13624254603)) (node (lf 1071952929991475342) (lf 864783491727163422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034056904) (lf 1135030259721961550) (lf 15034056904) (lf 15034056904)) (node (lf 68727329169461) (lf 7305586270103599759372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 774711502401011752) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691760790363645214744) (lf 1071934784021946382) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 70927023611969) (lf 8781532962685419290638) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 98967723868206) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 13154607172) (lf 1892581) (lf 1892581)) (node (lf 3178809) (lf 91270471270436) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 15838576728) (lf 10000375941)) (node (lf 128104447402121) (lf 6715371533333206204444) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101460469257547055112) (lf 105560633098304) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224444023324234301610) (lf 7231862342004387381256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 98960543219742) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 963865983540641822) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 1144031961552912470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421687) (lf 828739303156154380) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288604825) (lf 9371810772940340330536) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728715) (lf 1130537656821645332) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 7231862348601457147924) (lf 3285391) (lf 3285391))) (node (node (lf 6509813789) (lf 17047249022) (lf 6509813789) (lf 6509813789)) (node (lf 12953575599) (lf 11677581358) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 17181925504) (lf 7315726437) (lf 7315726437)) (node (lf 3211591) (lf 140748495257636) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 89620398456856) (lf 882806687940509752) (lf 9597689991)) (node (lf 15772000427) (lf 98966515908636) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 1135012667536048192) (lf 15772246155) (lf 15772246155)) (node (lf 1135037413527748780) (lf 127552476479496) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95667109314694) (lf 1335326) (lf 95667109314694) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 105560632983582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 1130484879457419272) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056435) (lf 90169483231246) (lf 2056435) (lf 2056435))) (node (node (lf 1253401) (lf 112155421147203) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 138549740404776) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1107970730551590934) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 9076680871163843870740) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 7822176175558769311768) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 100067638165556) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547845) (lf 1130537660042870852) (lf 16443547845) (lf 16443547845)) (node (lf 3539279) (lf 9076843009546522525732) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 891803991590617126) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 9371846809433940754486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 1130537662727225452) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 1143997876692082712) (lf 1062958370959065158) (lf 92919001325701)) (node (lf 1062952877763674252) (lf 1144000075715428380) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 1008918474234003532) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200723048) (lf 1071931485487562760) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 83418980840614172431630340) (lf 107213927350316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418967) (lf 14362001438) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553853078) (lf 16845471756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358887647) (lf 135249460641806) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 101715094462601) (lf 963886881576763476) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 8265060173910305767468) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 91269867700262) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 7305739397988488773654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 130855037943876) (lf 2483101701)) (node (lf 31338833174537) (lf 138548666662936) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 1135007169977909302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 8781289765007005958152) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1155085) (lf 963856087936163868) (lf 9445831973799331790956) (lf 1155085)) (node (lf 1466419) (lf 92366493253662) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 16912449614) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461525) (lf 8560027917512914272268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822122132367603810436) (lf 12214362166) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 95668786282536) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 1107970730014720014) (lf 761939) (lf 761939)) (node (lf 70926084087873) (lf 9002902898769591320590) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 85837127663780156267462668) (lf 1335408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564735) (lf 8264961095818015064110) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1269848) (lf 1876131) (lf 1876131)) (node (lf 3522875) (lf 747687704002871332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 17180917848) (lf 13221666949)) (node (lf 128105521160329) (lf 8264898035527627112476) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012103) (lf 7896161332227578953792) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 8707601867903835865096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980775231620) (lf 107215269134366) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 1135002771930857502) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470319301) (lf 1135030259722092640) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 8560172032700990390284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100615582834835) (lf 1135014321366990912) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495894168) (lf 9371846801737359360040) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1663131) (lf 10403102742) (lf 1663131) (lf 1663131)) (node (lf 3416479) (lf 747678907909849108) (lf 3416479) (lf 3416479))) (node (node (lf 794655) (lf 6198808653873847435288) (lf 794655) (lf 794655)) (node (lf 17114325167) (lf 963865985285799982) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1130531062167699512) (lf 7315693637) (lf 7315693637)) (node (lf 3375433) (lf 8560118002699601379364) (lf 3375433) (lf 3375433)))) (node (node (node (lf 10134610055) (lf 810731500307120152) (lf 8560181064089500958776) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 100066027552796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 9372081002112122585152) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 135249057988616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 106505) (lf 138551552344094) (lf 106505) (lf 106505)) (node (lf 9002857884217955877012) (lf 109956397858846) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 16845438984) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672658419772) (lf 738668410120208398) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677910025) (lf 112161125695564) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 11007123492) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 1107966880113164308) (lf 3490077) (lf 3490077))) (node (node (lf 29140078370853) (lf 774702706307989528) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 112162266251316) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1044943975603830854) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 101166210285606) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1044926379995103270) (lf 1138823)) (node (lf 96218610196615) (lf 83570400542744) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 9298077847537477845046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 8707493781512778776584) (lf 1908841) (lf 1908841))) (node (node (lf 900803497552822404) (lf 878294296783290396) (lf 8707908146763358076998) (lf 900803497552822404)) (node (lf 11142112669538808283150) (lf 10469900316) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339946054) (lf 138552156323916) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577896691) (lf 8781713103371979554824) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 1144021519279570988) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 1144037459110920222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 747682759824424974) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445881521099197104318) (lf 828740402667782158) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101165338640532) (lf 1135023662652096579) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107757) (lf 117659287601196) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 1130533259983028262) (lf 17248821471) (lf 17248821471)) (node (lf 3522861) (lf 882787996242837526) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630618117) (lf 3211639) (lf 13288276038) (lf 4630618117)) (node (lf 57728185999397) (lf 918820090991067164) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 9371846814931498893376) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108407095464) (lf 82472499068936) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 5167751181) (lf 10469531676) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 94563234840606) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 123159530176596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980596) (lf 107761535320076) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957885309060) (lf 918841539252813888) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719541) (lf 98967321215016) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 1130494775867523092) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224555201) (lf 8781695092272004923406) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 990878240020267148) (lf 138546787516483) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 9298023799943902789678) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 15838961772) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 107763145932836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 140753058660456) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 774704905331245084) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13490495625) (lf 9298113881832055013440) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639757) (lf 747672310840082440) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5301854223) (lf 112163272884254) (lf 5301854223) (lf 5301854223)) (node (lf 134702322573461) (lf 1144013269854748702) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 9372081019704308629600) (lf 134704470204565) (lf 134704470204565)) (node (lf 1112522164304265398) (lf 9003074034455920082956) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782161559) (lf 109964249645128) (lf 118209782161559) (lf 118209782161559)) (node (lf 499739) (lf 11274928168) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 891797948437413910) (lf 8389402717) (lf 8389402717)) (node (lf 3383707) (lf 9932832788) (lf 3383707) (lf 3383707))) (node (node (lf 794653) (lf 864774695634059288) (lf 794653) (lf 794653)) (node (lf 11806492703664705601592) (lf 9298167915131978907694) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 891820488761327684) (lf 6778560549) (lf 6778560549)) (node (lf 3440973) (lf 8560172045895129923620) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355901063) (lf 864774695835664408) (lf 1044936275599753272) (lf 13355901063)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 1135017065582280776) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140203773452463) (lf 828737104132898824) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508519) (lf 1008918473160097822) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 891797947497889800) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304224719085) (lf 7231871352502177021966) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1677893641) (lf 1135019264605519939) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 9371756731943835041836) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 891802896575283236) (lf 16980353181) (lf 16980353181)) (node (lf 3473695) (lf 90170020102166) (lf 3473695) (lf 3473695))) (node (node (lf 99517413531813) (lf 783709903281045528) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 116560312827956) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 1130537660177088582) (lf 7047274535) (lf 7047274535)) (node (lf 3178841) (lf 127554489745446) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 127555697705016) (lf 1204363)) (node (lf 8486322024707362447522) (lf 8265096191712208519192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 116560447045686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040680) (lf 6124958618387998687240) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 900812294652502148) (lf 878307490923020316) (lf 8781713137456840015942) (lf 900812294652502148)) (node (lf 131403384971431) (lf 139648446742556) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101173961) (lf 117655261069390) (lf 15101173961) (lf 15101173961)) (node (lf 16577880243) (lf 639588118806249484) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 11677491246) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 16912449566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 891797947900542990) (lf 53332287234073) (lf 53332287234073)) (node (lf 70927023841377) (lf 7305793436785970806798) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1269787) (lf 1135024762163740739) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 11543642156) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 1130538757541249062) (lf 942181) (lf 942181)) (node (lf 3522863) (lf 9002902903167637831702) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 134153707094086) (lf 9463472261)) (node (lf 92919941079177) (lf 1134992876326076444) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745221) (lf 9298077853035035983936) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 9076473698983914684424) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 1144000075715338268) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 11543085086) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 139652204838996) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041811574325428) (lf 134149814779916) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47830836387863) (lf 1008911880586788928) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107875993) (lf 7527136365566029725736) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810587) (lf 1130511268542185492) (lf 1810587) (lf 1810587)) (node (lf 141304291655872) (lf 9445795893325266255886) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 2080563215) (lf 16912449603) (lf 2080563215) (lf 2080563215)) (node (lf 4228243487) (lf 9371846805035894243374) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 16375832692) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 129753378816036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 135255903092846) (lf 4764852231)) (node (lf 3154485291) (lf 8264925057125391384604) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 101164197019656) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9597698182) (lf 123156241842206) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025301) (lf 1135007169977434142) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 139654889193596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1024123) (lf 82472901722126) (lf 1024123) (lf 1024123))) (node (node (lf 963870386017198226) (lf 13423370312) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 417835) (lf 123156577386536) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1044920335768289302) (lf 8389369933) (lf 8389369933)) (node (lf 3293449) (lf 7305739396888977145876) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 10200793112) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 139649654702126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 1044942876092203076) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 9002902910864219226148) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4899020805) (lf 107212584894488) (lf 8560181070686570725444) (lf 4899020805)) (node (lf 11068532865973856059404) (lf 9298059818845317169180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13758980237) (lf 117661166649416) (lf 13758980237) (lf 13758980237)) (node (lf 139654017663150) (lf 882780299661443080) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 14161436819) (lf 107213658636328) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 117653516173342) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 1130531058946473992) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 9076545759876487626766) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48929945329673) (lf 117653516173379) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1130533259848810532) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 91269531746326) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855906) (lf 9371729699350954491928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 1135006070466281524) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 138004279394392) (lf 7986798631) (lf 7986798631)) (node (lf 3342681) (lf 135251071254566) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548871) (lf 3490139) (lf 8707691956389057855526) (lf 548871)) (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 7822320307239519846454) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 1130537662458789992) (lf 15638257831) (lf 15638257831))) (node (node (lf 92919001325703) (lf 13087473688) (lf 9003056050843736145988) (lf 92919001325703)) (node (lf 846771849111306380) (lf 9298077833243826683932) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758931085) (lf 139651399532616) (lf 13758931085) (lf 13758931085)) (node (lf 70926084202601) (lf 9002902895471056437256) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 46732801155093) (lf 918841537910636588) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 139646433083422) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 1130538755527983112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 115457138711704186097745982) (lf 129751902421006) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 48932092846089) (lf 138551552344142) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 109962706092076) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 1130511269750145062) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 10067050518) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3408241) (lf 13154058308) (lf 1089541)) (node (lf 31338833174565) (lf 10201464856) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 9298167919530025418806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608430249) (lf 639585919782993928) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 85767142006812) (lf 9445831971600308535400) (lf 13624270987)) (node (lf 1071961176664260750) (lf 918826688060915742) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1144037459110920270) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 90169349013516) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 117108525670533) (lf 1135006070465912884) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 9297933724652820332584) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 1071941932995690510) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 70926889525345) (lf 9002893891570336563214) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 7379517380278345973806) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 16845930564) (lf 1925349) (lf 1925349)) (node (lf 3211577) (lf 6789149506826970382372) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 15972810840) (lf 11074117765)) (node (lf 101716168319113) (lf 7084306414808068325404) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512069) (lf 12885540928) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 100060054863902) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 1008901980485435422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974708232082422267924) (lf 138552827412566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805995245751) (lf 8560117989505461846028) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84023517546408279848181778) (lf 13087801408) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 864792845495992488) (lf 7822320299542938452008) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056403) (lf 738675561106538518) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 738671708655091732) (lf 3293443) (lf 3293443))) (node (node (lf 253977) (lf 1144052852273938499) (lf 253977) (lf 253977)) (node (lf 17114341567) (lf 1135002771931119662) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349)) (node (lf 3260743) (lf 7231952429390097743908) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 83567380250648) (lf 8560172056890246201400) (lf 10134560903)) (node (lf 11745452171) (lf 7379517370382741323804) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 1144019866925006912) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 1006739465) (lf 548894) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 12885426206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 698140414741495816) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056427) (lf 6789140487533087719438) (lf 2056427) (lf 2056427))) (node (node (lf 1677910037) (lf 112163272900684) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 139649252048936) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130538756467507222) (lf 16980386013) (lf 16980386013)) (node (lf 3162391) (lf 891794095985967124) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 8264898033328603856920) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 105565196386356) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 1130538759554515012) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 8781713118765142343716) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 8560181054193896308774) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8265060162915189489688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 7822338321638029361206) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 1108016360619688046) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370117) (lf 85766403506204) (lf 1071965570348023878) (lf 110511187370117)) (node (lf 1062952877763625100) (lf 116558702215196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 123158993305676) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200706664) (lf 1098953083654438920) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 83418980840616371656237060) (lf 11544059948) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802505322663) (lf 123152819290142) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1130531059214909452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358887615) (lf 140747018862606) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 101715094446217) (lf 14228414548) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074909) (lf 112161729380396) (lf 4094074909) (lf 4094074909)) (node (lf 139653010940118) (lf 137999850078246) (lf 139653010940118) (lf 139653010940118)) (node (lf 3391789) (lf 828744800714293270) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 134153572876356) (lf 4630585349)) (node (lf 57728185999399) (lf 139648178307096) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 138550679928886) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 5534689829625983565832) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957888523) (lf 963877533110681628) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 11274616862) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 17046683726) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 91268860657676) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957885309074) (lf 13087719478) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11511056563710617616408) (lf 7379508369780556333096) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 761931) (lf 698140415546802196) (lf 761931) (lf 761931)) (node (lf 141304359002337) (lf 1044913185855569934) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 103914386137229) (lf 917571) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592311) (lf 100067235512366) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 2056280) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 129757942218856) (lf 13221798021)) (node (lf 828755251310133384) (lf 756690506821730332) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512009) (lf 8265096213702441074752) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 91268592222216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707908) (lf 109962102112286) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 1144009971319816222) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1144037459111051360) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050111280365782) (lf 891789697939456012) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118207768879251) (lf 1144021520621748288) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845361676440) (lf 8265060171711282511912) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 16845553686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 8560036929110215540756) (lf 3482023) (lf 3482023))) (node (node (lf 6510092319) (lf 7084252369413516525592) (lf 6510092319) (lf 6510092319)) (node (lf 1144019871287656622) (lf 117659421818926) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315693605) (lf 1130533261190987832) (lf 7315693605) (lf 7315693605)) (node (lf 3457353) (lf 8707691955289546227748) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 819744752580083736) (lf 8707755016679445807160) (lf 11208351879)) (node (lf 1417261) (lf 7527136358968959959068) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 9298077857433082495048) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 140746616209416) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 149534520999944) (lf 139648916504606) (lf 149534520999944) (lf 149534520999944)) (node (lf 9002857885867424645268) (lf 13422362654) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003799) (lf 1130504670667014152) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658288700) (lf 8560027918612425900046) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5972893719) (lf 112163273179212) (lf 5972893719) (lf 5972893719)) (node (lf 1564843) (lf 810742498443296812) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 11006861348) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 94568200896536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 1130531063107223622) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 107763280150566) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 107764488110136) (lf 1204359)) (node (lf 100616656707719) (lf 10201186328) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 963870381587415094) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 8781280757807751200776) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 900812293645844612) (lf 774704902311346204) (lf 8781695123058330501190) (lf 900812293645844612)) (node (lf 11142328842320922066958) (lf 1134992876326748188) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12322848423038629232654) (lf 139651667968076) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 9445804897225986129928) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 963865983540813870) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 917534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 10403037198) (lf 53332287332425) (lf 53332287332425)) (node (lf 9408965512754617893054) (lf 8560117990604973473806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 828746454143238280) (lf 14362632278) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107741) (lf 1008900882047959084) (lf 8389107741) (lf 8389107741)) (node (lf 17248821469) (lf 1071947981182058534) (lf 17248821469) (lf 17248821469)) (node (lf 3359023) (lf 8707745990788493377558) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3277175) (lf 127556637229126) (lf 2483200005)) (node (lf 57727112224777) (lf 85767141703708) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 7822338327135587500096) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 7231799291609604079624) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 13087506460) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 963864884028997662) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 108861046964236) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 105558351306816) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 7379517376979811090472) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 10403086356) (lf 1827037) (lf 1827037)) (node (lf 141304291885280) (lf 9003056021156922195982) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 990895282651873428) (lf 138551552344176) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 9371810776238875213870) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 16846258284) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 130857722298476) (lf 4764803079)) (node (lf 1044936279962468488) (lf 94568469331996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 9371900858127027437632) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 8560036922513145774088) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301985295) (lf 5235040286) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447589) (lf 963870381587218462) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364932) (lf 16912449648) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144050110474928310) (lf 9445795892225754628108) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782145159) (lf 963880282359513160) (lf 118209782145159) (lf 118209782145159)) (node (lf 1007677) (lf 7896161319033439420456) (lf 1007677) (lf 1007677)) (node (lf 6241820749) (lf 1130512368188047382) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 532505) (lf 83568118448152) (lf 532505) (lf 532505)) (node (lf 141300197744825) (lf 9371954891426951331886) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 1130512371275055172) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 9076680879959936892964) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13356032135) (lf 878307490654584856) (lf 1098979471933505592) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 7527172387765978988572) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12249124504285601153036) (lf 1144024264971239496) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139654017663206) (lf 8560117987306438590472) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161191059) (lf 878307491728326696) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508503) (lf 112157702848542) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1130512367248523272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304224719037) (lf 7305658328797149446158) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825410069) (lf 1135019269370642508) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 100067101294636) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 7305649325995941199894) (lf 3490079) (lf 3490079))) (node (node (lf 95119098552453) (lf 8264925054926368129048) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 1107994370387132486) (lf 7449927751) (lf 7449927751)) (node (lf 3211609) (lf 129753513033766) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 129754720993336) (lf 1335435)) (node (lf 8486285992611741450374) (lf 116558433779736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9298113876334496874550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 78074452492296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 900809546141335580) (lf 9445804931310846591046) (lf 1006739467)) (node (lf 131403384938639) (lf 774711497837576222) (lf 131403384938639) (lf 131403384938639)) (node (lf 1671368) (lf 14362001486) (lf 1671368) (lf 1671368)) (node (lf 16309182643) (lf 8707502790911056789516) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525703317) (lf 1144021519413788718) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 17046683678) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 85221681332238) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 70927023841345) (lf 882783598196326414) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 237595) (lf 1144031961552699459) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 138550008840236) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 1153059504457252902) (lf 827427) (lf 827427)) (node (lf 3391797) (lf 1044917583902081046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 135253218738246) (lf 10000343173)) (node (lf 128104447402149) (lf 1144000075715035164) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166948361) (lf 9371864829330008408128) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 1144021518205829148) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 1135001672419213342) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 9372081013107238862932) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 135249326424076) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 105564055928896) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288703145) (lf 864783492666884136) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827027) (lf 137998642118676) (lf 1827027) (lf 1827027)) (node (lf 141304157438144) (lf 9076870019049658892302) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 86441664369572064459407374) (lf 16913031292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 112161863598126) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 16846323828) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 130852890460196) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 109962102112323) (lf 140753461313646) (lf 2617434119)) (node (lf 3154468875) (lf 783712104586002460) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 9298167925027583557696) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930598572) (lf 107761266884616) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95667109314694) (lf 10939662366) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915996881045) (lf 1144014369366392862) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 137998641618964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 6789077437138304417806) (lf 1040507) (lf 1040507))) (node (node (lf 7896026202252887867526) (lf 1135017065582231619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007659) (lf 9298167911833444024360) (lf 1007659) (lf 1007659)) (node (lf 6241755165) (lf 1130531059885998102) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 828743701202665492) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 1134990677302820888) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 9372080992216517935150) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1130531062973005892) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 9076689887159191650340) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2751668233) (lf 954852741401444376) (lf 9002902928456405270596) (lf 2751668233)) (node (lf 11068532865973856010252) (lf 9371846795140289593372) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 112713566560397) (lf 123158724870216) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017630382) (lf 8560172030501967134728) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 123151745400862) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 1130533257969762312) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 107761669537806) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 48932092846101) (lf 1335374) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056347) (lf 864785693971841068) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 11141341222) (lf 8523604055) (lf 8523604055)) (node (lf 3260709) (lf 7305658333195195957270) (lf 3260709) (lf 3260709))) (node (node (lf 8412490009117514285188) (lf 810731501045317656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 138550545711156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 138004547862616) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 140748629475366) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p25830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbfc1c04873a39a21cc0e58864a39b071c0eb88c8a3970f2418951c9962e071c51349d393a6071c0ec8ac693a727dc0e689d2a1c70a6436f90e2a22f178488b41ef83ba00cc13a81eea38f1a548dd51c581e604c28e1c0a101b5470605080c88daf1b8c370873a8da71b4c2d886d6a37346e40ec89cea28f0f148a351bfa37a27440e189dca37b071c0e88a3a90af0fbc2b1856508291eb642e87a386c21edc3d642fb85f6215c41e87a2a377182438586d0a373273c0e38b1094670c2428349d5939e071c0eb8ae6939f27740e68a228373068c0dc49cb939e075c0e581d31395273e51989cf03862752519c1c703a228ca667cccf1526074451151b78142031a8dac1a70346031a418c841106146ce05080dca3631c2c33b426383ce098c01251af85ea083a8d6c3c507b546ae148867aa35317fc20dc3e90835469e1f48063083946960f2860d0b811df63be91a390821d628d0c67d102d467e3e1883f0ead467600b801d01b9466e13082a08fd720f43f550cf8dba433a8ccc0430825465e2e086e50d36153a697c6010c59339e1d883d488030f9c2004ce3907e1f0a59bc2f5166d1bb60ee81ee8dd71b7437641758dba1baa0b3c17519ce059c671417582ea05b469751958dba0e4437651938c0218aa8c7c6e5231d28760bc84bb1439464633d82610701463e34b854ea31b0af42e5803703e1462e2e4843d0c4146261988785107e1e92067c6af0df9032e065800d019d4616371858d0d961c4a37fc3950ca21bc2297c6e3078e162c39987130c120e7c2b386ff0c7204d223cc58b230911d623a852f08f1461e2ae864b219d461637187330e2b0f1c38a4cd599961c6c6694ccf83b207540e689ca98c3333c6308c5b0e36317a667ccd5199e1c7c6664cd58e461ca466a43e58ae21bfa09ac6e10dfa1bfc34a85df0b8104be097800f02690f8e0f180410bce0b6c1238200813b0f941b183e281370274005809a8e870134207474180121d0c3a051838c7e119a8c0c0a508fa0322216c07507e2140c307842ca2ff0f3438b517d83ca0c141218220a2f7172c0f744d1899a13442a7459d8d86167431051798bb218b28b2c69506121b52003c007000245928bbc2b707011fe68b587a68e8b1d143fc8524a16f42dc54280b514ad45d6079815e8e2f1b8c38b47a990461ea28b9c3ef03c6013c012511f8956153a695c4490f0520ce0028001223d1d8e42087628e931d244194d279a56349c2a75171a2d620628b7c5e9009e10428b6c80b0f7d447e086911f0a4945ae420877ca2d31a5436a5167889a1e0e302915c8e971d2c3c140ab834e02aa8b2c5c90c42447420151639036458641187f8a2bf029c06e442787e2109a8aec3f10851456e30591598c260a8a8a9c3f122a5455e1b382a68eeb125c3a78774a1c30e7c53e47e1a1c21f828aac6390ced454e3098428a2a31844110422383ca088a8a7c0f302b11db62b4876ca29b0e9c0db4117824e045c012514b822a048c01251498b6e1ad28a3c261054d06de2b781b6a28b15ac26c514387e210b28a0c3f10c2610b2895c1a3225544fe0f28613044544f61ce83e0a2770e7c1f05139945e0d145b35129834644a23eec8530fb91d964118764a26f159c2b48a86a26b1a54359511fa23e1d8a899c6e10dfd44c642087baa25f184c11047ef90a61fba3a7c74f0fc11e3e423878ea25b432c407511983464462895c57322530e740dc51278f7e202c3c05125873643e2891c52522431eec88fc8410fed42e62b990b8a23315d488c511d8f76210440c511b834e037288cc3ab0371445e31c865ea22b209434551138f4220f442451118c1219da887c26105454436301862aa217176435a85b10c5518d62d286d08c6718cc2d28634a21316c42db8676a20f16942d3867690a31824368482590a2214c41248458d1620a63a7882887270e4c4224aed83862bb2882d0c51085440e1cd83daa2030d141ed50ff868242ea87ec0bf037143ee0f381e9070143e6130828ca1ef118c2a750f586ce0a8a874c6dd21d143ce0328097001a03723aac75507a943c63d9879f908e1e7a877c3f307ea153a866d0cd0d1d2bc663a80d515e142fe326827c908b158432686f08eab432c3d9474d8dba0e54326868b104a209c3aa874d0fba2114378852b217d43b61d1811d216543ae19e8198a1d3158437750e7824a066a872c5d90c5519fe2f284128cfb20fc3c240e38cfa16bc33f40e181c2005407147b590ba0f543a9c7530f691e763a9879ca1c7436c38350e19056216286fc08721bb05440cc50db90b21e664158798871312741c450d99866072c57750d3879a0f1439c43898712320463985650e32434c57785850386072c53d8c3321721ccc39a8b87190e321432686df0cd60f048608706a1af0a64412879790a61e5a86ac0f30049434e06a8aeea1a312ac26d50cf8d161bc4866c8272197211c42250c980ca03723b8c8530ee1431e42d877790261dda862c85310a1430e1b28314a183214442c87550e9e210c3f086f1217f14bc24c50bd867e42ee1cc83da8713159485e8b87217229ec1cb8389217542f61ca83872177321439a8c32a173068c061876d874e06e23a8c7510ed942de05880b3171d42d62db85a7075615d485981b70e02047435c41b78346047c0db50b3834606da858c091033542be322837b0a9d) (q (ReplayFast.packedGroup 6 0x464e8839192a3db0bc436c51e18ad206d28cccfbb045e3e92215c6130855461e302842aa2f7018c90550c18dba430287ec609233105160308144a17f10ec8f650b58dba461a857c5f7240d1eae02a87aa90a70e548f048478dce42ba41ec6e7216920de1ca90be90570fbc9344823886e49622cfc05f0b3d204e1f791f29023018c925480b83ba45ea37fc6dd0dfd033e37080ce8a5f14bc23c48098ae643f2379c6dd0de507ce0ee81f283e307740f841ad833e06b21fec3e707f90ffe1f383fe880b0f9c20241bf834206fa108c1df042108260ef8208883b0fa420e420d83be0832105c1df04151c2636f87088e0b1b7c38243938dba0e4a377c6dd0ddd107e1f4841e8de31b7437847078dbe1c1a3dbc43d24dd1de63db87788edf1edc3b74801902620023f1c81310211f6640987e28f5f204c3ec475f8f5e1d7a004c80b00111fee40587fa8f93202c3e447d790561f5a3e7c82b0f9d1d8641587608f4320f43d04747908e1d1a3e9c8470fa51ffe42987fe900f208c41b4535901214d2401c8030a69201640285348fff1ffc29a4801900e14d23a3c8010a6900263a38008a483068c920524f8c16109202ec05d249d4836031920c902b10e440a42ef87e20bba8ecc1e323b107be2e781eea353018c8d4518387e6460a1f2c6e107c9463611a918c8e870fbc3a15103878a440a38ac6e30e291db60d1876ca26f159489b40ff834a03fa350c6e50d4109b60f3826c8e231b8c38847138dc61c4a10fc1e5043d08760f2821c88cf0fcc23341b3834606ca0dac1a3036906ee0d181ba8407078c101420183c608020fec1e303f907fe0f181fe8437079410d440f87de103a20ac3ef0829191637386448dfb1b8437e46fb8dc21bea215c3f108550ae60f482b8896b0fd425a41fb83c607ea380c6e10e0143a61cb90e888230fbc208440d87de10323b5c0730ed51a9e30786a6a2fb01cc8be51858796461289fc077227d45be1f7916ea4d3121c208515189561412147c43d24d1083e2fa81df22a2083a145c28b06ce0a3a938c6830c3547c621e91f0a4df00e48f8525180d647be305915c907f17c48a891ee8f8718e432e448d8bc212323c2c1df0be60fa48ee8817107e1e143e19251041d49b60348241243d1e363d7878ca46708bc919526b8a72141217ec2fd070120ee304883aa4d300e48c5911d23e145468d086208ed7079418891508e831d043e241498ed60522933c1e5060e184410e521f83ca487a3f4c8470fd147c61f385c923e1497e1f4925ea4cb18441839168a28301dc8a051d581ee153a269c4d323a916762f8859c88070f9c201526383be083a919c1df0bea48ca90cc3a50701481e0ef924f0526481a41dc70b0d9d207e2ef92188b3b207c41d859ca4bb079492e5261805605f4042525f89d61072897c1e5060e44ba92ec305225d496e0389142a4b3171c8ee521f8c22487a8d8c6392361495e8d18084a4ab03c40b58148a45713fc91546a787e201d4281842a8c931924353442987e201ac21448418a2e287a410c8411041494e2e884bf0d511eae11682f5231246ba1b0c8530f560d82910c6052441494609f841ca49f17dc249841aa49b16dc33d524b85e64832924c7c3107e1fd4292524787e218142288428a48b0794897409983120262270c03f0125137626e853909c148c60319230a4870e6c143476b8ed61ebc3fe441387de104a920c56f036948fe2d3867aa47b176491dc6030c5948e61ba82a0a46f0d9c150523587860c4c1b283da8ecf20fc3b3459f8b3e166c919c2f3041d12361f78049091948c62fd9203235f077c8d747bb8f7612ec42087f70a5148be27186d2a45b16cc2da8024a407480c3e4448d891e104223fc48d08fe153a910c5db244148ae27c854ea45321043dd91f6a44f05540cc481580ae17ea185c30b061e0e022d1c841102a168a3dfc66f19b108860f282208e931d243df52258c0a11242ed8630a447077c02a91af8bfa46ba910c4490c55487e1838220a43b0f9c0178402a43718e433d5175831645d28fcd1f90cb9486634a86f50d651406280854ea42f1c2c071521584d20e028d1d1a30f75484e01791f6a423077c2fe82f9041d483e2ec86b8a41b077c2ff820ea2fb181c8be520b87d2077c2ff820f083a0bc427186d4a4130a4407252078f92480c10645fb87d217ec274841ca40b1b4c36a860908f1480e405878aa403171431051ff8c121b642db8680a3fb18848fdcce3102d47e62db86b2a3ef0f9c2e884b90805466636886730b8114361f8844b2331142e285853f0a19454e03b9152a3eb12ac28451f38d2a17942e051f18976100a33fc3ef0cfd47be17c91e4828b0fa420e81450ed21f1a8f6d1dd00ae47ae40e875d810a0c6e405875c86330c641b6831aa3d300f48e0405980b206f40a2518d83ba46328f2c1df23c9479e1e390fea3cb17d402f820e884b0fc4212476990461da2177c07108510bae177836505d544be03b912ea3c7047c2b784da82c3114c2ed862a82bb058400b815c8d7b078c02381fa8d6f1a9454746658d7a16a435b46638cca169c33151e18dba157405a86ff0ca209f48efc84b0f2720ac3c947958f6e1e528eec5f30c41476e12e8298a3b317a410151d786220c2412851d5899e153a8e9c66b0e99474605080c4a39f1a5435a51cd8d2a179435a42ff8606) (ReplayFast.packedGroup 6 0x15a42b2856714fa29dc38d86fe98df161c1e085990e321cd49e7911510b219344148c6ea7b331f49e2c58707821b049e253d78e664dca9eac39906820f7a9d0d3a110914f4e33693cea7a3055418b53cf8782161c3834c6f8e320e24345864f18dd4dce2c58598a1830f1c9b9479d8cd643049bf4499823a06ca14cc0d905321e7424c53cd878a43fa9e5c7350dfa44cc987c5df261e19829b0d36115dd4f2639a9132a78f157437853c582861c2486381be8f2301cc10d42c5871a0abc19181ed058a1e4413f53c38bc607f29e0c56326814efe10982a2a75f19341ca839301624eba9dec1fd2777179c2f18700859b09fc3c882cca773097413e53b78ca2157437953b5875644ca9d9c55d0dfd4ec61d581b6a7530e1c9d487b307aa0d6c1ac827d05921e463d08790a7531e3c3cf93a8a75f477c13f53ad8d4a444a9d5c45f08ed4e9e39193a6a75309f41ae82c8a74f0ed49d2c66b2747160c88a53a18fd613129cfc21923954e761958ce6a6ff160c9bf428387860a0a9b1c3910d4a1bba9aed36315dd14ce88a868b0a664d74413539b86720f6a9ccc66d21694e5e2c283c126fd4e5619583d4a72719b438353918bc2104a9c7c7550ddd4e362b38a7ca71315a49c4538b8b161cbc2cc53898eda42cc02280b902220092889c39122261bba9c3c5e508214e160708f0aa70712bc07f538184523fd29bfc66b0e0d4df6143937b8bc608029bcc39b24994dde1a28087033105d68668174a6eb0f1c1cd93738e620f829b8c39b268d4dbe2558506980b19c4602536d839a31fa9b1d36326d14dae22f8498a6d3070c53d536780de00929b2c66d22294d8e85c849ea6c3071c50647e3909a1f8c2c9535f85ba199288ad1150e0d4d763e98476a6931b7c36082af26914d6e307842489df03642c286df0ce212643ef87e50e9e1d1c3bc8859037e13bc38447e18fc212529acc58308be4d4a3bac585028610643ba81bea6af1b0466153558b5e18aa889d11305914d4e38387e109314d46054864308cd4d3e1ba8288a69b0f6c1b78288a49b0f1c39983e0a40b4814304924ca69704a48594a978ca22a5a400c80110b54d263d68708a68f0f141f053458ad249f29a1c6c10e094d062c48598a67f158c2cc533d868a027289ec733078e44f299dc6010c5d4ce6303821c8f3b1e743f253378c1e10a23d7c7af10994cd642587d708ed42ee1e18335217507ee02581faa667084c15053318e9e125a997c5dd03f94cb62b49128a65715a40dc532980ea109a993c3c306760f7a992c3c905fa0aaa8cfc055087217fc042919f08394c8e25d852922c200e43de92bca64305fc25d80392246100a98fc04103fd49ce22892728ecb4b6c15f8764a63b011409981a30362153a86ac06d21a94c6e2ff820ca4331ae435982b124314c6607a82b8a4c30114064525780e247ba8f8d25723ed468e0159261234647c2942c4bf25094c5e3a78804a62b0c6c40e85f50c414c4e15d81f0a62317d48c5530f8b6e1ae2986c39d07b54c2e5138a2d0e3628ba984c02b087e4af2983c04703fd4bae2f492ea8efb1df40f85305847e080234cc69905714c0e039830504414c0602585e705c6080297fc59109414bf63f884f2a5f7012420752f98bd2013c20a52f7878643fa97ac0a523054bce0178084a5e316dc2d386b8a5df17bc31052ed84764972975c04f0825043608681f0a55b0a4c95652e9888e20aa972c5c925c94b9e2ed8453105549de02692769057012441552e5880610042ab84a925c711dc970c7d710094b562ed92d4a5bf0b641004d2b80ee34aa96dc2bf25b54b7603a8782a5af181496b52db8ba607c296cc4530c5d1fe615883168ecb1fe4198410d8eca043296bc44d05dd4b562248410a5a7184c10f52d18c0e18b2967c2f316754b3601c82bd03e1498e02f82f324c5200e3f58802a597179c10052c98a6e1422963c5a503fd4b160a780fea58717740ff52c1878a42f295fc7a906654af625d84028a0313ec28052bb857a46343fc8332a57317a410052b787360f6c95ac36f05194ace0218455012d1d062f481fe813f18f42759248806303c404f80310e814ac6033818d01251d061f487410c79491e02081fa8eff01ac92347658eca1dfa957c11d074615cc85952ad8bea08c4106525f80aa08c49304f7b8bfe018c33e920904193de67bc84eb1ef518f6030925e85070cec1ed426d850618f413652ab8c22087a954c2690b814a9e27686c28c37206430d52a5837a13c457e52a38dee199226ac4d508294a862d7865c84db028c1364fdf9fbe3dda94fd11d0c354a761e383e0a3e718248f9529b8c02486a94cd1071a5d4a5e3009290a52b15cc93e5293897605ac29252918bae18b2947c3cb07014a368b087c6a4f717ec274927aa517159c37d523380be48ca944c2dd09ad1eee3dd87b6a50f158c26c5175a2ea3d0a8fec5f3083617248fe52858ba2100a941cfb909da3f0a940c363063949fe3018630a4fb0e748594f7b89e23f8a7bccf7909d23dea93dc7c722c2149a5d4cbc102862ea28ccd1991f6549e62b981b49fbf13ac2768fde8c4b091431746238822103c2f284da8b3718942cd8622a4ef135433f527580d6109a939c06b230d49be23180aa9aef35d46bb854ea4d32b6c1918ad2a497498c004878aa417480c90652078bae18aa8f9d1090d9d))) (q (ReplayFast.packedGroup 6 0x369469b930922424a4a2cecc7924aa2e3a107d26d1501056e0c68a80815f36b43178db108de0694057815b02b20bc418283091afe37042ce93e7245a31e41078b8f00aa20646759131230d16762a485430a0a0fc46e085f509c606940d393eb004a078c6b685cb0456083c2ce805b0f1a345c904820a815f36b40d281a71a9a1d143c283ef015e00940f28d7e8f0b069429e8549034e369409c8d3709b212ec0b5888110fe009209cc1a5034614f42a4812d251204aa057cd4d00be18bc6d885f508de36b43a293eb1a160dec0d283690346069c1f79173004a0a1c6b680330b9608ac057813902e233ac22587851b5104e643580b110c102be02f81df034621e442f889f1206233c05781390276492a9f5c42f087a36949f4c5e111811d166d6862f1b62342c3a28d7f27c34f849f3c443087a33ac9f2c0431b494f8691685f518f2342c3109255903244c48c38a80a45b08ac1188d6d008233aa3a2cd4d1b622a04021803f24da461c6d28d371b821ef421e84bb02d613b43a251438a12450a8c3c043007e36943db8d36a2f716bc3304c798b92172c6d2804f1ad92e3e2f8862091831214208462f9a16069c0d2862f118200941f78da5006a0fc46d485b90b7a1d2c23785d706f60da46d68431171e0a1c6b686610baa11a420087b90f8219f4671875f18f233ac40a89091b8236843168225048645ec6bf4c7988b21bfa484c057046624225c7c3f11b520fbc6d28dad086200d42de862b08b233ac02b862d044a092411f8da11afe296c91887571b8219f4671917a94b708b4484c187010923066d68d0b03c635b4019836906f60a1c2dd862f0e9611bc2eb92070cc211a421781e31ada114c2268da51b5217543b487b908011da60f28d7f00c617fc0f18d6d034a19f4671863d0bf610746a68dc109c6058c18482f11b42089c906474b834a069c916462f88de342c3a582250c5e33ac2eb862d06f60dc43008607121118be3a582250ed211bc6d68da5007e34dc29e8549097613642eb85430a92116431786050c0636a46e08505086213a463c474b8ed23694013846f0bae0dec1b48dad118218e43008a5b19d6010401f82871ada34dc33085d5097611a420284590f8218bc3a5824d259a3682460c8c116d333ac52dc0ed1a1524261518908918336b43b48da508de175c685837b06d214f42a48041007e0a1c69b84d90976116446086258c0e1892460cdb906f6068c1b88d7f05464b6468b829316d202c452d4769809e010c0268d6d19d634dc3b488c09213069c07389089183013469b804319d6009c6d6817d02c2181c30286031afe36a46e084e9233d1da62a18549044a08cc1148da11afe487c8be8607044237046a682f100a636b428484ed24aa1da43e388151b5211248c3446f9182342c2378b8f1b491876341861c971f010c540c0ed19d511be6858db5118215340d1853d0a920fdc2378491171e09d46b6804b1a6e36b426c84bb01622a025c7c53d0a9a0fdc2488d0b1b6a11bc1b4837b051a2e3a9efc60102c14b660d380e49213039468b48c186d20dec146854d034a14f40d38db51a164f946b6827527c212441f7802503ca16d44608d7f25b208949ef81ef1b521dec2ff80630cfa083414880e51212036468b52d983ca35fc2da85ad11ea08ac96c8db0a7c335b413a81a5034e4f842378da507de00940f285ad1afe104422a845319d6094c11488f4a7cb342c6da836906f60a342a681a5034614f40d381e322e600942488da508de241c05888a4a7c706940d381ff03c616ac01253e1834a069c482890700494f7e8ae844b0892094a067c56d074a033a924c4e9249217ea9eec3f507e2141a9edd119008a301a9ecc4ab09b14f561719240a7a3099c15353b784ba035c9db53c98b62169435c53b9892e1fce3a787f2a76f0efc33890e284ff179493b8413017e06ea13dc27f06a609ea10bc21706314ed61d586fca66b157499a93b6a71b15d49da4c078aea301a920c5e7040531ce2ba8c7285530cf410b824e854b0aa41b782a4a1b3047c92044998746126237fc6ff21b14db636593d0a6d312e463d5361823e13629aec153033144de2ee8202a203193c9d350e18e72166263ac56921d931ce08e8c07875642ca1f2c3ab2232122c1f24477815a11da5f0c3c70e664f525d3c56727911bfe37f8c80970f0f141514af18c220872429c25d10a52bb638c809c94f30f1c1ed40ff822212cc07f46ff95de1bfc9b64a67878a440237fcaef0dfe44f49b446ff990e4d8437f8a6714ef0e741414a6795de4d8437f8a6726ba2e1c1ca864d15de29e43cec71b0b0e0f0406a879c94cf29f45338a7694fb0e7c39a932694ef070c53e4a67873a4c9c39a8c848dff2bbc9ae9361170e1bfc0e18a67073a06dc2b4932d2166301c0568101023a2f8453b8c0b0e6a31bc24593ca94ef0e34326871b0ab21a94378884910961e843c9883727720d745d382c9078a0c7c1ed46ff94ee1bfa53ccaed14f129de3358c728dff4d745778b870dfe29dc38c871b038603548708af118ea31ba870c569271931d624f848b223229e2637c39f226529de5c385870782070c06a91150c8e1934327913714ee0e748704a77a79231d23b9c39f0e6a0f8237fc1c3278a161c1e086ff10aa1dcc38481bf0d7e04dc63e85890a1214e463746ffa1964f642c48c6f0aa2) (q (ReplayFast.packedGroup 6 0x4fa20cec00b006601246d2819d087e36b20cec3771b5206742378db486ef002c01980451a6e011c6b680491b4a009c00880131b6a06742eb803100ae14f46d0876906ee35fc6dc8861215e345a29ec48d02f61d743c043778c7218042e087850c72004400983690a7a19dc48183768f0b1974060865e891b1754966446f8c0a175c226862a833b36d4467819d085e1234237819d119e36d4217848d0f09077e0f18047004906766d888cf033a077c6da8da50bc24ba20efc80b119e00c46bf80550d4201140ef8d369017067403b911b01d6345a0efd1a31b5906764678da900ae36d40d181a7118236d40ef85f319c202b4018819d034601240238c791b4a35b447b80cb04de202c3bd878119c645b420d841d0802117c2be92e491ef122c6da40cd84de0332460c027005e00b46d28d6d091e0a14066489f8016446a350c1df1b690dde2a1837106ee152435086f50e2522062e4840090f3111c0b5478590f237720b5c48522dd00c66da822502d600c43c2887f9b6208dc6b64031806233aa0b5c22502d61e164678139808e04e20b5c0310e9608940b547698c0e175c3b4474b9afe35b41148cea8e931d24929454d82aa0652249c189012500c6018800b08a3077c46741398bc60a140ff4031806600f4112889f034a069c018802503ca04e422c8b6880630dc4018836907b605160d18450806308942a1854900620634249814503ca487c449850902d6153421588c08a9b07940d281a3034e023c3a5802504420cec228c451119a074c44844518386072c44e41df891646d20b5c5d725a10516018818d044a150c2a4814502d6175c228887f24e505ae249814507e2220409c41458926446c2498031044a05140b5808f0e964a420b5c785012d05162498031031a063c0b2822511ee10bc4578145113e00ca0a2c54d0a8614f42a4816b1a8e344c6bd8d771a6235e46b480f1037a13ac2fa814482d7152429e84d90a86141c0ef816b131a36446a48d891a6617cc07881bd09d605124c6cd7319ea08ac67d8d5d097606f42758b0891ef1bfc45788aa892700c40c6822501120194034806b0926263437f44938a861524283837b06e20ddc2eb929724fe0aac18e88f715ae366c68a8d891b2e124c9524ad795ae34746fb8df31bd20a4c17c84ed17552b5e1b885430e2e153429e85491752383c69382f909e206f456b4ba99752347c69684eb05f2305e5d58c170ce2308a5d4c29309262ea456148f78a860dec1b882ab0a92141c6ac8d111a9235546b08d6509d20a4c47b4031806234840338d4c9a4308940198d0b807a024a44fc285113d00c60188a1b80161e1601e803283bf34841158d1482d737ec1158d8c827336c43c28d7e806322bc09b82250a8614f42a4809b012610bc22c844f00a2019403485070272136450d8d750bc607fc14280311bba35046f6816b1bf500c60ef85f51a2e342c6d68da9006234da6bac5490a7a13642a181370a0e33d467d8d7302d635e41158dfa9ae737b41158d7499f735cc1158ddc99eb35041158d309437152429e84d90a8604dc2838d8d1b123614699816b89d612ec0b58a1a821b174c161810c99e30dec1b481a3034e031c065804705112da601e8096910306940d3888095030b6426d498d915e01ac455495980ee4b4a4abcd7f046236c2481d1b1026923e6242828c841f083c67d48f789262f0247ac17109d6467a467c0331a1603b40748ceb00ca345a460c6ff115723044558433087a37a2460cdd51bba10dc6ec48ab915637b2457c5e10086115446048ab886237ea44fc04127c522562259256912706940d383ef00860092430c37b06e22182440c1e30082009243fd27f0a1121e621f8dfa90d719ac693486185464b6242fc36906e20f6a41fd1490cbd1da6121862c8e8b175c9aa86608c5f012c9ea459d8c0219da237c44308823762107ccf5086633c2072c37b06e2069c072915905dd056e02b841c816f012c09940af8c724692019cd0b150218bc6d88dad015e3684685846f06f60da4107815b03c607941438d6d1afe094401985cb046a17d441f88f90c4223d440c8817016e44c43b484011b52112c6d2415b8c5e36c46d680af1a1616746d0836906e20f6c0ad459d8c5e36c46d6846f0dfe083e21e93e527d5056e0d189cb034a068c29e8549034e023c048802507de16ac6d2815b046a35b4100820f1a6e13640d584bb1155083e1f88da907de36942a18189260204946a693dd1b7a13ac25c898c82b722540e988f6815f36b43178db11a1611bc0d281a3034e02bc10793eb0b3a37040ad8d4d0e8a1bfc5b4926d031e02446bf8d37035620fc01283f1115e13ac6d4483f8346078c4498785845635b23a2cd0b0c5e36c4057846f1b5a083c9f5815b0a86152428386ff089e2da22cecdb1034a068c2a18549034e1afc2ce818d031634dc0d5874502c614141f8802503c607946b682531afe08ac4494745831a33ac0d18305067a35fc1188a508b3b1afc6d881a50a8615240d38d4d0a1213b42ce8745004a078c0f28d6d1afe172c115883e8e8b05941f783f11b4a36a422d80612492063c25d8d368b3b06940d3895712b20092107c0af1b5a18bc6d88d0b0a8615249f08d7f041e37040ad8d4d0a1216742178437085636a22cec4ed0b3a1d14675808f0dfd1d1663c81a5034e08dc6b691730096) (ReplayFast.packedGroup 6 0x1c6c5d693991821298e66591b9013a0d141a08cd519a22e64531898d0cca2d745fc864d03da32d43528feb278642b2531d3ef275e298a535ca6b03862b62531cad10386298a9d7c1ed275e2a4a9f7ca4d03862aaa52ecac7038629721dbc25d076d4fb619d809c85f7050c17d49f7958e071c4fb53eb82a601940cc53e984623ffa093c56f074e02f4093414b8776052a9f3c2931ffd0b261c282c8a7cb02fc0da51c1a2324f6c68891c127a14f8e9a4869526a5465e3079196972f4e9457f458f8b1e153a5c6d0b909411f0e88387c28dd71bac6488b9b0c9e3332375c6eb0c962e32375c6eb172d4f862f286b8a7bb178c32e527f803e006406d429586ba0ab493f82948f5f1ebc9d553d58d9647d29e3c69f09660ae29dcc2b706294ede15782c6a76b084c1e4910ea73f007400780c699ab3354668539b87864e6a384c6a30595052e2bf8708828f19b49e24005829600140a35393872235e29c5c66b17854e2601e80c6a7030ad418b536d87360f829a4c6950da1461e1e59186a04318142e04c298d2a4f243684bab98522eb41dd8bd6853b084c5d582a506ea0a7280fc5fd041933ee15a8cfa876f0edc336857f269120fe810883f203d0bee1dd86c105f633d241fc5df107d4d9e13090f926cb0a24023829b8bba080214bc29b06b60a5a9b1c5d90c5a16c435a53618bba0a2a777c2331ddd36c63038db0a6ab158408493aca6a7169435a534f87764dfa95cc04f25714d2e2ec86b4a687096c1b05333878a0f7298dc00f002e024a988c04725954c262278506a60f309466986c119814c163339114a5cb0ed49bf46758ce619d2306c6390c1a19da96cc38704f904b6005812ca5a70eec9d252cd854e0a8c03791b2a57b005400580c88adb0e94357856d0e01146e28d8a22a35b16c43164c8d873246b2375c651191909ce13986eaa1930a8c152826721911bce32686f2a28b12ac2039144853b1c2c14e52ad83ce079415141ff85ca49c40ff47098d821c2290ac6e724290a7614e8314a55712ac2b5840709ad395e72b82a4a5534a9403982a0a54b0a9c150929f8c1a088288fc56b223d48fe91f8d14a51312cc2a75285816a193c2ab8532a4ff08141895273a4e24c1c172527185ca179c17446f3872a09f48ef86f2a4c302b4895525f9e0e09d477252558c0e088a929c60f0da130a61db83bf1851395e30886d09ca308d47fa4e3f9ca238fc11a8e56a497151c29d84d8a47f0b746034533877e19b429951c3a3863eec9c08e64a387470c11882371f4948b62c19352a43f019403482a0a42705449cf51c39c8208ac7274ef38c06470c3684edb9de60bdc76d520981aa050c76e52079086431467a51fd99da368c11c8db2a3f31acc17351d9807a0252094c56f025138a670d8e21046a38a28e5c6030da1470e2d4862c994f19bc65342d385a60e020afc06702bd46c603492aaa08f01a4110441f8cde107a822d04720861a0c82251ab885e18828d1c57f1ad1146e63f851b19692bc6578913f043601cc28551878d961c5a8b9c3370a9945668778134a29314e4283511b82a6108c285410f87f211d2085c10f0006042a866c5390a8a1242857c065012d09e6326825d04f1383e0cd819500ce025a6fdc4ab23c536169d987af1b0937de8e1800b238137ce35982e89b0b15743288d849bdb18e41444de98b4a48fa6dcc37506ce0dec6dc4ddd86ea0d9c17347498e92349a4d1c04b03fd26864d089a30b812e363268b8c9b13081c77846c98d9236226eac2a31b620a9a6ded0b324c206e26dcd0fb25520e026d8c06f044136b60dc90b3008a47026d4c5a90b4a1b526c6c3a11b19037e03680de9b43012420a4d9b8d3617026cbc48b09413646034821a9b1b0a24167c2cf070119d633a85c09b131b142e04d85816a4eaa6bfc3a701860a32690c3a31a4135ee32590cd1af104a61d08129018606ea6bcc64b278d35de08e83a303751dd61dc87749aeb0efc9b24c23878a308a5d4c72317510d5e21983569183110c460462588b2189252dc05514b5242621c89088f7710f43dd4d73886647f213fc5e504fd35a61df939290c317bc4304d658b8e2e3a6b0c3cb26d90aa604382a89abb12ac9b04d598b064eda6aac22f26213536221925e9a9301549564d4780724af2382c5870e0933d61dd8cf49a83018c98d4d3380ca446a698c55926c534b621f92129a4f00e49424d218ade4d2a68ec5672715345e2ee93049013068c404498d873a06da34cc5e313190b5616a869889ab179426a4741809e1d025d3c39f174d34562ba93b4885701dc2154d13809e4762688c1b927b60322093c12703751c161e0870499f7084c8e54cf58afe4d0a13fc40d0ae609fa670c3a7271131e61b783630511308e87a83dc97570f249994ba9876a4d92584c2a3054e02849b34ad787424d3c173498d808e0a141014357805e172485f85f30b9247740178819102e44c467184030a2a056a1aac35706aa2012481c57d09524ee427a48f7805a172c85f469981ea1a62460c5c9253e484a26ac04d09a921862e292709017019c079818902bd1e1670f8f0504623bc23b4cee51de208a470f413f827a04fc56d41df834a069c0ef475d8c1619da350c5df23f114f6242865c833b067467588cf14361a82237c5ff00c619f48d5820c88a31814903419d9b6a0674228437788a6)))) (q (q (ReplayFast.packedGroup 6 0xde41898da31b560df41b982a30dc6355c6a58d9905ee13c460b4d579a9e0bd42788c20986b0bd437086e3180630bc38f8c309253078c1bc83730626000412b85dd112a1b9c37293f912521702606c2f5125d30161b58a7f86e61b8437183db0e7124a61f8837906e60c4c112892919de360c6a88dcb1b9229fc6e349298a82151c1f8850f180a352c6c58d8f1b3a13a417b8928980b0fc453a8c051ace356c9188d56980b0bcc4974a7f805e23d253aca7519f237ac21a8dda94eb29d467984391bad29d6218843f19ed225637286e323951a9e28386d2847b372c21b8dc880b7072c0e18a748003000402d823d1b5e10f46d3423d86fa08f41b986a727f2182c1518001085e17a4070882b1a1a03a468c46a78002016c6d584371b5d091e1238433086e376a123cdeb087a375a105c4311bf90006000805b849636ca000d401048e08f41128000800f37240318d82800319f41b983791b02368c2fa92331a9e4ffc40c91310d4e0c546e182f5235e4834105805b1b5634643718daf0002369c2258895181a30146dd400180020104147800723ee34e425b8dbf05c606248e246a78cfa368c9ff8819226248cc6a78ce31b5e29fc6d5844f0d4d29fe6d192331a9e0dac1b9853b0dc6350490691a91f620a4417884e323fe202c6dd8d390ce21edc6d3845507b642cc61a81d314fd500611e824b044a205c6d98d8127ff17d431092010b9236dc4578da6a7fb169436753f98dce1b940f183ef0bd217029adc5c90b8e3792988d2eb093a4be28eec39f27f1469e2a7801508cd39e60348041047a025a3d3c5e522591e962e4843323b91d261ce81b28d530b043a445a185b64c42292c09f09d6168429286a910621fda04cc067007e02622cfc2f306621e943d3867d0b3d1e9e3d387a5106219f473c44ff89fe4d6a8c4d1892419401e8269041086240ca7e7c2f10cfa48327d8c5ff234d39e635485a124c507ce01d81f29cb316249b74e4d9f62393473c82271cb13ec67e78233045a3ec27e7cfcf0452401a9fdc56b09ad04b600b812ca24f00ec96d912708090f7e1cc801d07bd2c9e3278b26a7f31cd437e512d8ac64342874c5610b2644b487453f787360a0a9f8c32107a94e8630284248f5b1b7c12e87ad1ad12e5e69886a527412d3e5cb8b4ea7974fc4220843b204923de11b88f681cb495c0724909805a24228acc3b922b12bd619e8af4a55b0dec0ce864706d20a32584c567279521069568b0889df0f0427742b38a3a2102089c11305650f3e1e78380a7eb005400580c49b43184c2e0448f891e36829f9c76b0a0909ae1358644a7e340a421a9036a7df399472f84331cc10b9e1d28700803b0db41b182e6801f007400780c8a773078c9dc53e58aea1c029e1c4af02c54ee60f38288a75f4ebc73e84331d054ebe21d844120f54e66323819c856712cc1594d118aea44640508d10a58b176c209528f8d823162288cb0b0a222c32802c2f516753fd61a1812521613f360f18fcc85670acc9624fcd83ca093a7d3c5e1081936862f08da09cef0f2c36293b89c9701ac020809685af44fc12942cf85ae0b3a721c6e305624a3a71fce4b1cee390c11582371c7d39de7258239045e38fa721ce4304623e9a725ce4b1cee089c1198e3e9cef40141148e769c973f347d7822d1c9531ee63d8fed1fea08e47274c7b98f639941178e5c98f708c4116901c8a33146428e8c7a85db4be4176533590a62be2938c5b10b4a1aca8fcc1e303d216fc2d691f89be749c46f941699f0e398c0b48f54a53b19441ca9334a2d3005c0058132a2b316040a181bea1b716f42d586b89d8f3b1c0d58f60a15b07b47e24feb9ad244146bc4f39a20a1bc2777c15104320c62773c6bd03f606ca6cdc1a31b350b361668cfa9c5306dc35c42cd94ba0e7494e82cc9b3715d48ac4d5d8bce1ad267dca0f18b9335634a86b50b4a45a262fc56f1ab9304619c833f05712f8e79a86891e710c3605e811b036503e618680f8975b003400580dc82bf4c6c0af4bab8082024a5d1d0ef1b36153a5cbce2904723bba5a7cee71e2e08dc7144b3385720e02595c251049e024431549f7857e0af47ac40f981f21a7634e82b8859b334c5078c5d13ee0e7c8dc9327059a4dc499e8a5d1a2a4e344c693db180e31cc2ef809d2596063c9e4821d0c5a470c5ae42cd93ee297488c80ad1a2a46e46038101271a191c63986a3013a0c7c1a282cc94bb2a4c0e18b10859b2fe45ae8b9903da0e341664a0f83962c424fbc9f7141e317c0e58b12941f283c52e81d3171a2a4a52ec9f718b9283e4fb8c61141e29740e583b5157219345cb4b0f8ae6046c9f24af5829a33ea535c7b519e929765be8c4314ba1934335835b0d161d3441380e914c71e3c41b4a5d96fa310c32693a4941f27dc62d81cb161d27de668809d14c64dc46658c111756297485c89f7068a0d045078391175a2e8c5f18b32941f33545958bd30e3619b410390b5169e2bd24fbc71b13ee283c336855d0c9614cc85a868b01d20d4c86b4a5d8e36333c52e8a6b068a19b47f593ee98231c6c19d833513ee333c33683bf2172283c32590b5222a0e442c38ad0941f2bd40e38a0e97c71c6c3368207169e2b448568af4975b1c6c5f18bad182242b624c855d0c9602b42994feb840e2c445a7c0d3279e436c14b4b2b8e362cac9cc8b4e99ab) (q (ReplayFast.packedGroup 6 0x82c9b48dbe82e70f740b9432f82fe13a4419924882e701046d7859b04160004372836b0a761b8c1bc854709ae0f8c6ef8e070ba220846e681731abe14941748d430d5208046a3817f26420b042d287bd2646138c36c87a905e2076c197452580ce00040c48baa82e7373425c85d1082e0dac2a083730a8e04dc27581730a0e149419583db189920862e8820b1042350c6a387bd22c22d2c6af84eb25250f8e1f18dbe9043000441043e39b5e151c29d84d7082e15041f18b4d026e13ac2838b371b5e082c2f98c171b06361c25c8b2e969b0f8c5a68d81182f08bc6d14c0d9a9608bc6a84b4d9a9e2d2e020800125612cde3708cc719661a9425c84bd17ee0b6469e43e3966e0f8c6e14b379b5e17cc1058b4b1b4e12e459b4b4b80021dac6a74b3782de027a597c173013d2a065b38b650e362d8247dcce30cfa1b9c37286e311f62d342e086110c12361c6f191a90ce23502494c6e50dc6184418386d090f32d2c5a386a5165d208602082d9031e1e9698d81308db708c45a443dd8bce0f72329c315045a2cda31bc04b25bd185e6e7823919fd166e2ee859b07ba0f8e2a3853b09ae150420b86bf0a0a369c6d783e31b7d166e2ee80012476370a262c4c50cde19c464144c598ee19b463843e3897213a465943dd80021b94370930124961aca105c20b085e185a171c6e10dc61cda105c2e304160f7467e8def0872305a171c3dd04160f8c1718cf687c710ec2cd423d885e128a105c3dd0002010411e829b2572082c1238dee8417000411e92b900820a6c6d38433041508f6217800101360f746d584c502ca0aec03380690c6e10dc11e8d8f1ab60bcc1179188847b0f74217853b0a8e091c11e92eb07c62a0231bc42f1b66185e0008632898b01042178001012d0f7621783dd0db61e921eec3dd047e13146ef823f000224a43a044c587ba10bc2218617098a08c431b91531b0d18de0f185e902f63602262cddb27f2182c70093f90bda17a431b861d098918de8b7846900021d041378819104221e431b86830ca521e643c8dfe8c2f0f741f884170dce152c1bf85410a76078c2e186170b8a05ec8cb8d951bb600041b983792572352416d83151b96401470147a587ba33cc21780010e8217a41be836b10f21d66415828c87bb0f74220842f087a33e436dc0011c950f76000823f181a33f42178e4a847f078c2ee8d9c80030f7411f842f22a600022cdc4431bd508fe11f8001800236aa11fc6db23960f7411f822503c6184c0bd85e30bce36cc2cd87591b6d166e0178dbf0b3636bc91488188eb31b9c37186830cee36ea36dcda700020f740f185e902f636aa354ce071bbe38246a186930d5105ee37386e507e23682000c00102f633b2171c43719f105ee0bd83dd047e36ca0bdc2250be610ec0bd85e905c614f690084c58dce1b8429e8db685c70f740bd93f90c22205c6718e1082f70f7411d8da3186a369c6df8057044a1b9437085e71a720b8c0bd8d570eb244c435984b71a1d05ee1ab802f087617cc02b86db02f6337c3d28d731032205c8988ce31a1e22040ad85570952131422f857d100534e637286e11ab930d66d3822507ba08ec21d805724b2207418d8d570302368a1eecd8100020f746764a758dca1b8c92943dd94ea30d421d8d390cfa205c1ee82251aca49646df4c359a7219f440b8787226229d41ee8225186a35946d38daf1a5a36fa687c5c90882487261ac6e50dc230d46878d48986b1b943708d0f0bea37d461a84471b5537d68d5816a986b17a41be836b0a76151c975882b09b60a3461a4d3994ea34e42218dae9a9317142e38e0d10f237d269cc22507ba29d46a48d278bea01546d385c91aca36fc31085c910322074898831b243a349c6ab84b71a72059402582d9026203cc0b68d4e9acb1b943708d0e9a9329d41ee82250dce152c372837f0a8214ec37081e307de17a46a49021232e370c6b28f7aa043352437286e11b5649647bdcd0f1b7d35269fc881719c635246dd860b0c1236ac708cdc3102a36ba6a4cd491baf346440b85f51bae03b46864dd799c617a497480a11b5e36ac31e8f7b00da353a6cfc75719c648bc7d84d0f85b6357261ac2d91a25303621f8dfc8d031b9c1be83730dc6182c92b82a10d0129d61ee82491b6524a62f4892925d2343a494c37d06d602b443c828c87bb0f74000825687bb472c6d1854106e60de42a381e30bba367449486030c4e0c541ee8505180a1b843718c09190a321c6408c7d0e361b0470843dd83c617746ce8dab06f20dcc18a836b087230141ee8e051c0630d46c7492983c617746ce91cb1b4624a400086e70dca4fe42e08c0d1bae00bc53a82250dca1b8c6cf86cf0da205549018dea9b3f362c6fc92230f160c6c52d8dea981b40846e1837906e60c5460686e3138a1b844df89b10e3630146cf5021a04210d411286e50dc61b3c36884e302aa0bc48ff8d8f2407061c44351ffa4163ec2810c2250dca1b8c6c385ff2042379c36786d109c60bc453a920d2406056a810d0211b0d472e0008ceca0430dcc1bc86bf05ea0c544974d9d8dce1b941f890209b33061c0bd8d3e977b171485f4bbb977a19ac5dd4d959b0e362c43c8d949acf1b9c371875c9aaf1104979461d8b8a187260bcdfd087633e2494c37906e60c4c00085410a8e095c44a89290c0218142878dc306e6) (ReplayFast.packedGroup 6 0x6c0098097068a185a0e2c407038a26a428e8886838b0f4c20389a90a2e264c474898d038a22da1f1c9a9039a23a2180c30107c5149681c8fb704ea3ada1f1c52507de0f8a30bc31301390f4e1e989468bd30f148cd452587e2185c20343d3880e149421b83d307de0c04814452587de0f4c1f1c3f120490f4e1e883d3080e10c40a2842f07e236ac29243d3880e0f4c1f185e9087a10c41f8903687a7101c19783f107a609342f484310c2f10f481b45e987e20fbc814843720490f4e1f883ef07a6401a2aac1d30396224229ec5690b310f4e20383f107a640641f78431202d101e18083ef080e14f214ec3cb053914f61f890348a4b0c4c2514407a08610cc81343e3885e16cc2d58630865f0fbc1f8832f06024f2a197c3ef07e210bc2d985ab065e4ebc3158e8a865f16ac2d9842f07e20f8c218832e87c716ac2d9842f07de39f41f88e7b086e18ac73f432f887a18ac742431387e60fd42ca85970a9d0c0621782fd8b6616ac31542db8dc6162c8774177897e1012085c1ab02ee042a11fd04b09e23e1a105c30105f9041e2d2917a8207041c0818a4a820b2cc4521810513c505f61ce934682f73c0c0758e6282e74f2c9f7416b872a19342aa86f082b72c342898b0a813f027c557412989b24e1c26d409f8c322c5a02ec09d07b60e7c39b404f8b16128a003c56723b900060ad816b000e111c000400782b612140b94001809e027c0038407025200040ad92b900ba0b6c98093f904161b941b586e106f237cc2f682bb0dc21b8c25b817b16ba2d9c5b2871d02fa366430d417d99ca33fc684817f24021b5c40d83d1257d05ee11c822f19ca33dc674832f0c22341a027c09f0002056c95c805d05b6013c105854106e60de422a8e791c96025c975806716924dbc1898c0d18fa30240a18aee813f056c0b584531b65001e094800102b64ae402e82db26024fe41058d3b013e33bc0bd817d1b9a08fc301860708a60f8c6e9800725d612dc924409f825200040ad92b900ba0b6c9fc85ed009e082c22a809b1c96025c97581651b92019c25b809f1aa105ee000815b2572017416d85e90416078c67785251b9205ec22386db1b051496000805d2602056c95c82db1a7633bc015812902fa17a41f7820b0dce1b9402b85251ba6205492487cb0f9212dc3af881d25f2353404284851b06185c8d288611ba11496000805d2602056c95c82db1a7604a49fc820b0dc61492203c1290002056c95c805d05b64c049fc820b2622101c8b7845508a6111c0b9853d1a76373c6e68cef1b9200ac2e2817d23fa42fa29ec4b70b220aec29e863d19ca33dc67f817f065e14a468387fb0c1220744308d028c7b366411c861ba1ce27a229ecd4319fa37bc0bf802b00ae49242948e090ffa18443af8a5b1b2514963088d831a9a08c429244078a8214ec160c3890b3104a6000815b041604a4160849d090a0e246ff86331c0a37f43448c808583000402e93011a7e056c95c82db080e372a094c05d0002056c95c82c1260234fc16d8dcb0d461d041058129080f45bc22a8453088e33e46fe8deb02e636640158239177a37fa094c1290dc21b8c2038a7b18fe321c642857b0e3a43a2160c00102b64ae402e82db26021b941b586e106f237ca02ec00102b61d0402e85e90c6e14ec2a384db25f2121c24282c080bb056c000874106fa0dac02e92f9090e23e202ecda302b605ac2298db302b605ac22a845323fa4fe430d86110c12111c2f685e9041633b429e8dab102e338c0ad820b1b76360402e8dd68c37056c0b5844708a6115400092b906d60de417481250a82151c28291fd13d22d6c0c08d0719f213a467b416b8002056c1b585e90e820df40b587588bf736ac6e184e91b5d179e03185fa8b371b045b345258eae3f3c6cf4493830e1eaa160c37d06d60a320adc2c102b50f8e6e4837306f2180c3038df90ca6362a160c23f058236ca198c06709250b060ad82c11ace36ea160c2c10b8a185410586830bde0cc40ad85251b4e33b46d191fd005e166c30f9131103a0c6c6d788c10f6e296c6df800103c6179c98083e28b3717bc34185c50416186a292c15b0662082c67685251b0208c4693415b82b636aa198c15b1b5600041984525800215042a38613248a01dc976830722850f8e0bd8d348583056c6d5823f1b661b9c371875d05810f768a9868086af47dc88e918a8583078c160835702f6178c6db4357800236041188ced0663113c72542c19b4e0b042e4820b25de36ea160c20b000220648988db70272343401a888108d205ce37386e127b9056e1ee83e30be605cc6d7859b082e082c00086e50a761b84371854703c6135c9ad83571bca188440b881b19c61ea431e8d53058212f469e852508b633cc43c881502b60aec16c8de709c614546e388fb066216948f642c19bca151c29d84d7041600041b58379168e116c2928d3d0d520b046e346a9831a05e44f2435787c605cc6d783570be6082c35484b9097634146a285252316358c40b8ce30c791aa62a3853b09ae05cc0008b5887c705cc6d7859b082e082c00085410a76151c6ef83dd09ae381c25c8b4708b620841f185250a0e357c2758b5687c73734703836b06f2350c160c2e905822cc20b9cda70b3605cc00086e50dc247f41f185e726020b6c92586ba87c736bc2a3853b09ae166c0b9841708b6))) (q (q (ReplayFast.packedGroup 6 0x2ba388c01319c11bc6009914a822f004c08b46db802643f2131c01304c51b5e00991a48a5f004c2974135802604d22e0c0130b81009600980248d4f45742d784668c47459c00592d48c431cdc166461d8ab22e5a2fdc043081d16762a086e30a8e29d435344c58cca473426c446f88de13145b6864b16dd1316328864d17d511be5f78b730c9e2ff20b0cdc502c23012123c607048a411a0b0c24702c236ca1eec057087249ea123c16107ba36042378ced0482091c0c6809a848f131412386fe898b090403492b288df24a436c86d7046e370c6d78443171e205c671881522a636aa1eec001040a0f7412986d907ba33b41158daf08862d221eec6d9045617d436b859d0c42205c2628ce30dce0f746d5846f1f6218242fd44c58db21674102837d06e61b8c6dd82a30989167611585f51b5e10dc21e8dab1b4e01ac1ee8043115e36ec6db861d103245ac0f78d0d090e47640c78622848f167412346d9800235c236bc0010b9635c2311c53b0a8e188a2cec5410a8e49b4284842a82c30584121863282c3167430281610c6609346d78da719da1aee21f86fe8b3b1b9c371859d0d761b8c2a0837d1b760dcc15185470a0a17ec367c6cf0dae2f343358bd08daf19c43378cc48d9f32845e0866d193913162628bbb17711aee2a08547112a28cc37286e30d53180c36746818956135a082c1ed04f5040e08181048cd3123c9f0870083bf004c0ef80328ca7162c388461b8cde4daa30bc39703590cd61e183348b7b3c3c9f3905e8b730f1488745b38e621c5219ac3350ff1137e8cc84df044e39422d5c3bf0f5915de3f1816a8aab0634285451788be0efc33880d7245913be1e1877288ef11dc32e44df9fda08ac80e44078676440a1facf39279d0fce1a2930c87c70d446bc43d380020df41b582888027004c1f142fd878e1cc489d41ff856207fa16dc56b09bd06ee1d581ba80370e6400d41c59af2192c42587d708e905161c5938e80430e443aa8d3080370ac419a82e88027051417e84591362071437082fd093a0b6c2b380130042347400d80c9018e34541e983f507e643b48a690da87eb071c0eb88cc87e721a40e5887687a7071468a85670b32150c37085ab0b7a185c91f86b9131a101a00dc021003603742dc85b30cee16ac88c831307e60f4c3358661174e0fd21f9c3f311510c4e1898e1701d63a82189c0ed01d238b216dc01b00260c4c8da803283e7117c27741c58a2e07142dc85ab0cba0b6c00981f30042031c0a2849f08b2147673380ed1d750fc607480eb1c290fbe71580ed1d3d0b6e0e281f305b61bc43a042db838a1aec0f9c1a30ad20b6a0e2c9b1038a07cc36d89c883e7071438d89be838b16e42d98677028a18540e2851703e625844c389c912ee11642c1866b07e20fbc6808d0306250fc674b83ef81d61a349b587d9105907ce2dc85ab0a2e19742d98677028a18540e2851d12aa259c4c584590c9636d40f9831320b507ce32583f107de000467f8e0b1be237846be80570cd2106c2ea8d7b0f8a0e441ca916b03e514762dc85ab0a2e197400d802101ba14744bc88f30c9603546da8f3d1a460c4a28ec021038a05142dc85b30cee145c2d5865d0aee006c37f80dd08b219ac30d85950a3a1a042aa8db521dd186e74b80eb1e8115de00980210ad2165c2bb866b2156192c4a984591d2e031c0768ed88aef15a430a8979117e0e5c6bd455580020df43358e0b05121aa228bc5b3028a16ac24e862a88ef42e432f43f3838623621e9c66b0cde0fd48a3891e85fb0bf40a243018b1214120a2c30107a616e42d583f100260fbc010845b093a0fcc32e89b10aaa051449a894d0c9636d423b86e305b60c4c2b480c70a2e227223bcdb5127216e42d98677129e19ac8558e0b0625051624e85b90b5619740a284770aee261c32993a68aef0ed41c581d70396074c2bb8967115221f46bc8c750122213c49088fd0ea64e522bbc38b0cd642d446a4477939225e44c5838b0aba192c22f8d791b0a074c4258915117e1f5c23b876c828b1274371814505b60c4c2b486d68aab0f4c24e83f3136216e42d5865d0b66006c0108555034615a416d867701ba0fd438d86d88aab16e42d5865d002600840638555126a253444e864b01663aea2aac72903a622ea1f9c9b11a3a0f4c1f983f50e46251a1f9cd1d07a60fcc1fac94f039623ca1f9c3d307ea19ac1f943f59272072c46c43f38b7216cc68e86770ace1b841e9801b07e60fd401081450a9e0c4c2bb80dd1e82155449c80d5119915561da85550e0e4e3442c864710890f4e1e9861b01391b5e00d802101ba1b5c3a0c8ed038622ea36bc0130042031c36b86f18c9623540e188a48db71c6c4e246d9939223b44db89870cd603545f146d79dae03a479e46bb91c6070c4584653936e194c4bb46a98d5225bc328890c8d53192c32689068d03008400d80dd07e60fd432988d512ce25e406a886a8ca7192c4c389c911da18f622f86318cd60f0406a922c8c370f4c28e83db06e20dcc189451d86d20dac189451781663b5a1e9c3f107de0c0422d83d3080f221c0e388e887a70cec0c683d30042006c06e899b130623a4904892e847f08fc81a43d387e20fd4197c5890a0d0c064ae81c58036004c217832f012a10bc2d985ab0c5607141f783f11156101c1808431086e377c1e9832f085e) (ReplayFast.packedGroup 6 0x8941a640c7802207940f1904f1f7a08ac7fb401983ca00440f188ed003200c600882250b6a05641cd88770061006600c89428063007c1eb80c68033004411281e503c6006447191c2803303140c783d1003e004411280190e7e21bc8f08b69093a197200fc0c5040e0274164820702b20e6c00893b90c8e00c40f488ef044a16d42d681e503c6007c1f888fb0712063c9a2848b27110fc6103801111de08940f2801903c6043468591c2840f081c164c011044a16d42d682c8871318b48e142fb91e60042086c8e9002100de25e80370219008e1df90e280230ea4008890910e5004647f83a9105624242da85ad03ca16fc0f183f1018a2cac39f82fb067a1ad401188bb0b5a16ec32f85b50022006482c88b7093a0e24315841322ba414c8178433207920ae062882b0b5a16fc17d86b50b6a07940f18b2b067a008a415c5ad0b7e0bec35a89091176081c83040238b5a006401190d9023e37ec26e816303260244415490987e20562477c1e703c6490c0ac48e5874a1ae246fc64d219d19762b48011003e42cc32e91e085f70e8c17d48dda48a4fca3dac5710e01098e1da87b526fd087e0f1802504ce098c963821e9193112493b477d8b6e19822e9c5d3005a242415f82330ef9230e11d86369183111c177410d81e2043229ac55d08be14d2459c0a508fa460a23fc1a30b1a12ac23f8c5e91630eac9f2488b86761b4a443c05302e247ac5c74883805e10fc8f8487d8b1a21f21f8c0c507e105de01c817690fb05549ea4331807e0cc243cc39b26651a062b1868090cb1c8c972463b8bb2473a2d9c36f0b65039603880e48903120431d4821889e49420b5c72702d50d663708d9a852b0d6414a4741873e2c221dbc38d076d09e61ca8278859f000416745b386fa1d0209ac58d073e0f1c39881350b6519e625784d883d3079c0f486e3078e0e021e6c3cd07010bee1a18820840f081c4a142f7855e0bea164c62d03ca23047ff822b20a9031e4588158818b031406388c883b30c8415782c8818b031c06288870cf20f141e383ad0aea0e7c2d685bf039a076447788c311be21942bd866d0e4206dc63991150c8e0bda33cc3c524fe16ec2da83c70cf216b42df891911ba26844d580d30cda3c2217bc6b90e01031e063888303ae21e2063c3a90756159c45987010c8e21e417b80c7110e0eb44d689c1274a25fa43cc8790e6a250a1a4c2dd069121e61d48d15110e0eac37085ad0b7e250c43c809d078a0f1c459923f0d724f04445897f10fa24ac472899711fa246a445c8ef038e222a459c5ad0b7e31d471440c5818a079c0f1839f050e05621d4c8e5038622ca063c9c10e4626b2062c011003e03141d480c69193242c46481db11b9242e0e681cb127923e60c6850890ef4ee494888f8904307a40f1882090df074c459482185ca04948fc43298b121422149c2931f7d0bde3978d14840f26ec39489ac837715d40dd415990ee0f0c485886f078a006401182f7067e0d040ac81e511fe239448d8883040e04ec7be42f78b7e21dc1e383c30b6a1b44485886f078a0d8c0f281e903c60b9417b88ff1f9a0ca43fcc90d10421fe47c0482185f220847f6490da04620847c543298032008c0c4815885ef07940f1891b040e3e947fe8fed05ee0ca41198f7d1106062472748fb937623ec4d2490b90ee0f0c495490783da3f0246cc71b1ad121be4728877120e23640118877078600640ac83c5003e036c1e385b50b7e1b4448581c710dd242e0f280d31de23c3417c8edc91b321dc48583c50032007c06d88d901a616b42df8f0b03861ae44c688b2921721dc483c3c51235241633888fd81b24f1246cc6a311b2001c47281cd1349236643b890f078e0f0c1e289ad13760e54472892b0342248c4e0891b055e1c6c2c385aa90ef21dc370836b07c21b8c46c873691f71c744e048d990ee0dac1f0890f0b5a21dc37085bb0e32058432f842f1b6e0e2446c48f983ca078c6d98d710456360245bc8d91226242c325890490ef21dc0f381e9073e22dc1c0487790ee243a479c1e303ca23b626f88e9844a238e2da85ad0c59236646c89b30c9e25ca46cc6510c9a25b243bc877137619344d648d59d5e384c1148ea6917726ec45d8922919b3f047fd82291cd523060f18fc4917f3ecc72e82291fd922ee352898e90ef067487d839d0b5a004400f80c50b76197c43b8eba916f004400c801f0346031401948b183ce07a41cd93b927320e021d4c65b07524ee20b4c16902f2060c0b78e2e915306040b68f8e914b212c42787930ea64b641ad83d48cbb0e9c06443f18b7616b485c83a70cba4ee21f7c3f107dd22460d08585112122767bc8fdf1fb122562ab81f29123117c971488783461b841d590fa90f3068c43c488187864c3243ec97f0cd626b243cc3c3073a43ea43bc8b30162243a435c08d03ee093a434c0150016031a430c65b1afd211636e85590e8d126e2be841909351c4e2ec9134826b04d438941f3834207ca420c58b0e660f1c38948338ad24dca416c58b01c5208617b82f31ff91fe67c582f51ef91f8e047808900491eb62e4805504624c546ab40138142011400941358c1244cc31c81348f5701c421347598b1245423aac049091e10542f287008c7718ec05284668027004c86a4675802619d23a0c0131b711b2600986c88e2b004c42040af8026)) (q (ReplayFast.packedGroup 6 0x15fc36f865f0ab6067c0e088030fce1f340d4887307ce0fb41f48513088a19743f084c300f604dc0a186bf0202042419a819106822492238c8b508e2159426384970afe19d4439865f08ea0f9c1f6927d020211cc46885130fde130c43387cf0fd911ce43984710aca49f408084c7092e197c23a83e707da068440187e70caa130a238c4c7092e15fc33a865f08ea16ec378847112a2228c28985690fde234c28a887a88e3131c24b88730cbe11d41f383ed08e2068423987d50fd6223c2b4927d11a2040428984c288e721cc1f383eb08e602b4996888e88e3131c24b867510e60f9c1f588030fa211c423986470ca202b4996889707364ad49b646f190e60f9c1f5897511724cb405688eb08e6068440187d08b77125c32f84750b76195628986fe8b7721cc00386a3174e191c32f83e707da0fac26087e70fda200c3eb81a108e2234a263c981092e15fc1f483eb098e1f9c3ee84950cd6195447044c7892e131c32f85590aae19d423a851312be22841f28950898f197c2ac855110e60f9c4de80070d46131c080927d1169125e36f86750cbe0d5424b88ad0de216ec2ab855912d60f944ce45bb86aa236c0d085bb0fbe19544be44978dbe19d4439865f06aa0fa41f5819f0ab61c942dd87df12fa125c24a80d10cce19c448b83c522ae4d1a392c3550ef119d61aa89990e5622d43a7857f0dbe21cc39a87190cbe067c2ad8725100616ec496884310aa26f44d7867511b20e4c48e840712211d3e3a788728e5721cc399856924fa04044e1886f0de2197c43185590dba11d41f383ed07d6256c473851303421caa431c8730e6a26f23f7c8730cbe0f9c1f683e924fa0e74080932709861f9c3f7880309e6068436088c6866b21cc32f886310e2042419a886c90ef1b7435f87e090df0d544cc480387da0fac36f857f0ffd197e40189450cbe26444e187330ac64dca3f9c8410d7e11e433389810fcb0fb41f483eb0afa12543f984f28fc30fb41f487e48e9f1ccc4e1465f90e6197c4c8898d11ce071c442465f8cbe22d2378c3550afe1de232fc8730cea1c0c1aa83e907d6266437888e7130226bc32f866b0e3612544de874f14fa21640a5892c8ceb22140e088e68cbb1b7c2bf87108cab161432a45878886221a1aac5890cba161c2b4859910e621d44b8932d015a1ccc38c83e707da0fac33a86dd0aba11cc3e8835510ee1f84470435587d60f9c2ae84730fae0fb40e283550de31bc44734675936a23ac4e3865f1309161e43785890cba19d445a819f0386234c05986df07ce0fb41f585870a5921be40188991136224c43788b4913722f40e188f09133226c0e188ca9127162432e8675006226f44b888b5033e0f9c1f683eb0dba192c23887d113021ffc2c288e690ef1ccc4dc48758ace1cd42cc46758aa2166440186750e6a226c2af89328ceb19d445c855f12e9197632e88e690e7200c4a2465d8b1215942cc89af100619744a287190e66260432a874f10b24e5c4e1486f83862382388c3ed07d21c4241cc72f07c90b062b282c0905716248fa415982b2007c20584d8904b05842a747e3a4ae142a3e7c7cf0fc5204e21284270b4a002c20845c188221a022c3c5870b81201630782ee9007072c47347e58b764bf23f1c3e707d2020422247e18342161c3ff47798b0625f2395c80309851c9636f83ed07d615fc4008cf487170e2c394866f21691c7615883371ac11c462dd87f109e917062c188d688eb239c2e08d1d08ea270a364c66b245911d623a849d12e1197e2c383e907d64e5c33587e088eb161c36f85c10ace06841f483eb0cbe260424b87df0fca1f4c2dd87790abe155c0e381cb0d921cd49a084748d9321d449d93b1113514b697084728a2b16040d083ed07d6145442287f10a5917060e385c08cbf03544c045c1937a072c24e865d03420fb41f5865f1266259443d86c90caa170442287de8cbb16143788937227a197232fc6dd03420f9c1f683eb0aba1ffc3e8847108e6192c0568941265a197a380c6cb0a151bc62c2858713111b6e179900c8d93263432fc65f0ceb15842ae88a28cbf1b740d083ed07d620143a786550cbb070c453465587d20fac06a84968b831b740d083ed07d20fac4b4897b0aba161406a9331100907262c081c90fd206841f383ed0b761b744ca894b098607040809345117114b61f683e9027a13d2265c6a3000d11d61f38ba7073e191c23a80ad265a22b44319159264e2262263c4c70a5a132a2dfcc610b7e1cac3928cdc8b7f31842df8c6885030a0416745bf8e3a31aa2ddc3eb07da1d1a2dac655004916b61d5857523810c9e3468825279d0c962d68325064e2f9a2d6ca030642282a297c5670e010fc65fc8cb50d4a33421d4c4851f4d0e861c383d487130eac68843598ab20c8c1a7c2af27590d363fd883885f700f403291b7021a476209ac693254d004600881348027004400942c980221f8a103c011174507a6008835883cf004433a41e580221b220f1c0111125056600886f0822f004408b410d80221c42063c0110db5031600888128063004429740258022170200fc0110049006602f92108023043417d801900220894018834f02b2007c0f380c70752068c72180c50e71031e17d801900220894018834f0b7616b41d183a1074a21bc32f8901127e252432680c682b30bec01880190022) (ReplayFast.packedGroup 6 0x2af214cc25d077a117c33782988e431c8458b48fb8c9e2a5a479c0b50166295a008c575002123c68f785048c87190c23348ef8c96193c4f848ed8c96193c55f48eb939a279408489e28c87190c1c048e99512297c3388a988a332b0c3358ace856714641598a0c91971c6c7f545e18e3217821a8c71b06a10bee17d91e88a6b1b7429a447f8dc611fa131c72304c50b7e4658af085a70b7c16944c78682131a0e4c14f0391239e2eb910c91c7019468541778ba205da45ad10304c20f14956839b116922961c388a491c30f4c6c6410382ca040a46dc2350ec90d5e21e835691af08d495d41e9875607a21d8c3b107662b2a469c3b1076a0ecc5674465987602d45c0426b8cda31120ddc46504d5011e101804b008e06ea3d6c4410f5922de0ce88b72559234630285049197256493383050a15231e0e0862a918b32a45ec867119b122f606980d51789226644c850a90c7218c5e280d51595228e451862c84cb09946f648bb868a095a45cc19d119e22de3238cf0916b0b3c14348ad8cd627d2380c1550e01229e2eb936091471084301850a914316348c346358b5218d244dd0cd27f5226625886d0912f010c01f84d89127019c035936e911f108c03c488da2a64cdc18c47f384ae1fcc1274889898a136a443c50b096246ea438c0d310e1219e44380d310cd221e58380d7159d0a369b2828c90db0e04436869d0a11200e4019048910b066c26a845a90f709841cd937d224921de2d292a090e71524436487181aa2f1a32ac3c50736451c2f486552212441c90a86d68cab0f1413092a5228e005c32a486f82c20e02436c547278e0e02433c0d51791218e06b80d31605209e431882715c5218e06a80d715812186255850500ea47d2422c6050a1520de36583188ef31de458e482781a62ec2401cf55097e409a3f9c5dd0c551fbe0d29288879b1b8c13083cc8fdb16942d485a7057246423f3c06d229d1f9632b92f111610cb60538466864b0cb41928c028fc3095497c845a865b0c94503832d17c91f7e5f38c690d4a314a3eac7d518bd1f7629c92c883234f648e681908fab4e1c6fd47d18b4a180c20a845a8f9f0a6c95c845a85a7000416947cd81721dd60a98774817b02e405e47a582a6141c03581928f17054c9bb43ed839a07541f68a3a8efb16448dc458f8222163a3bccb0b0d4a2b4a3bac14f003d1c9e58e8727162d1d3e0a7811103291d3600f82c926b91d26211850683b7076c395c1cd15cd1c9699b850887db16445c6435388e21bc468a85bb0aea31bc1a9898d21da0fb42d1c3e5261d0fb62dd84710de2168c018937107da21d2354c2b70d511c466de80a307020b5498c88b10b521df2378c4710b761cd42d1458f8e2a130e884931887db20b41f680e109851206240858e8d7f00fc3d2467581d639a2264c4c911610026004878a817b02f400f427d816a193c13e465f8cde476a32ec69b01f612d232ad109057111c62388cc68bc315942ca849d104913ce033816289970fb4261c6cf1e1111c623881c3161911c62d185bb09862a4489e90b908e2330c6648c9f161a2e5406a91d289872a442d185bb0caa0d4c1e281a3227a26342b48c75073a4cb49a284710996199408884c3236636b40378261080e16e46df91091665130e4c68665099619742f084f30cc63cec2618cc28cbb263433291031e16063c0758e6a8cab2a442d183530b76263463a84cb0cca2f3c58680d32709178657e8af31b0a2ada2ddc5bb18b1132635184c88b77072c58645a39982073458644cb89962fda186c3a70619156e1c991df106d145605f912a89eb441469844f381aa327a265c6a519650fb61f68ac501ae2bf2263c11d0329130e325864d1715125e08d80bd0e91125637291768277308409d8b0c8037006c2d140098036002223ac71b23a50d4e2398a2086a319b432590b50d160d4c1a890d688e7071c586435ba74a1a2c1ad8a63104d11c6661871b1991111622984d687c7192c2ae871b27561f443eb90c510960f8c9bf43ed81a603545e043eb8cde035c3a643e982020b2a1f3c3c306724c321aac26110c10cd639a937083b343c40ec43178c060704316413d890e04f20e4c153223202fe05d80bf003d07062ec85d7116106a612e8022832315bc868401b80360734473413d875615d43aa81bb009a135420a85e11161006e4d3886f0352064400d867510e6197c23a83e907d607044b188bd11e20e744c480d50eea240c498813d264e22320e0c1a90fe621ca0d4c191003619d432f847510de144c4b18833114106460d4819106aa25f42c288da835306441aa88730036267c018899d08f2199c0cf865f07da0fa41f588450fbe12544be4191803606442c081a90382072418b813d11190c5e439801b032206a40e085810392050c49883c3026e197c2ad819f0cea0cec9938a7d06ca271c43b83168393197c2ad819f10e60f9c1f683e909ea1c443f886dd0fd2271c26584c08383160432f855b033e21cc25b83e707da0fa401888410d7e13cc3f087f10dba1fa40e4888909862f8408489268353197c23a851312b5064623a895b0cbe006c439851311e211e442086670d7e1f9446b401b90e6197c1f383ed0dbe125c2bf8471033e156c40187e7032206a428987e109861304360810102121a8c463801b118906a623a88d0832311d437f8471092e))))) (q (q (q (ReplayFast.packedGroup 6 0x186c69493168e131c2438b82bb0e4e32c40b58663131a44f43758c9116262f545cd866507e2034c05a8ed51bee3cea393c98d05761c843a0869e8e431cc429e47178e121c5c3908ae918aa2ed43318c3d17064364069890f1bee3c1a390c16b2762313c3908c568e2f1c2415d84b70e2e198c61e8b83121e1f7c33290588e2f312c38b87218e5e14f238bc16b18851c260b580e10e121c5c652913d19611c5e9ba8cae8e1305ac62188271892312c3978f0e8d7b05ac668469f82d6334a191c32305ed0fb63608ada81af035c566421786ce49ba0e6c33d126a02f40a8821682d707343be83ed02d5164e130871681af035c0698b04839f181c18c41cd839e07343904591926e2a420e7c1cf05fa073439341fb81ae36220dac6bd03f606d22bdc6df0dba337207fc77501fe007a28dc51b18d514663968519159115de633826b84d61efa1dcc70b0a110ece1dc83b31805118e1c2939c87170e2c581415988c605622a9c71b0e55137e11284de8a671c6c299434f8ab20d3a28dc4e312250ace1c2890283b70acc28d40fd81fa1a7a0c8c56f0321075630787d082d707340ed816b131a0752288c2c921ba007a11ed107040505ae0e68abd039a2c2c0e68b1703b625442c9893f0aa608f41ce8ad30af614440b5834514ce1d3c5658591266905ae332839d1dce2abc4b0816b24c2198a288c4710a2215da2c9c57b1639146639685188b232c3c89580bb0e9915ee2bd81cd162d15ee0e6893f03b608f44a889690b22259c2a98b1f0af61c242c985110b2224fc0ed896712c51c261c69119015a301c080839f101a203c862878f0f3e35a45658a67155e23fc13bc10504ee191c1ae8709116125a60e68ad292cf44643988d972719258e4b184a092cb193c9824963980e044488c93db017602fc245874d223622c419d8c28847b08f437f49239246066a4b0cb1d162e23fc585864d0d4a3fa24afc1ed1fd1257662983f91865243e328890e92b7055487541d983b2240e1d793f08d930cf448142b587821b220a6c14d0569118e0d3846292ab027c577456b826606948ea44638ad6153c231815892a7117c94e43b5870a0c841da4937926e2a72090c121011e066a2bcd25d22fa116a2bbc5790aed237e1ca88de92a307340ea494f8cd60c9a4a6c049270d184692286110441252e92290470c2318442854949a2b6496a4a3ce6f27d24152456c8ad145d251613482a6812701a40494215842a022c03c423d8b2208f24a1c6270c520092305d1410c160a9244cc8990a0d182e1509109220e182c2d9494184ce49ba49fc93f08d24bfa49fc1cd0efa2be495781d583aa28ea396c72d0ce219bc58d472d8e5a2c1a491c01303311cb63368b008e5719341ca8922839f1cac58b81cf18c51cae396872a835319b40d44613866e055436683190c26142a49ec5b126a51a7e34f82b892770e545b844df89be491c63d49398c321a32135c67104d524de3608a6c8f7f19bc62547b38f7e32ba3d8ccb10cde336a139c2af071a1ecc139879f276d05662b5815884e71b743d887b306c2432c1394935829a4e02499c365250124c6026841090032ae44008ad0925f066416e8192925b16948838dd4923f0f0448f492780e60662490c63f0dad0ad615a81152705246e083929091fb23f46538bd691fb19b49c548ef84d24442400c1ed15550c7691c831c808f0eac2ba93bb008d052e36f84a91002052a1dac3b514d507de0fb81328f5f4f248bc4631868642c229ec57521da4ec49c6930f1a2902be51180af124913be2c48874815f46fc0578a1087eb192c3d79392815f4cb405680af11860fd438c8735142e117c28b84ef1b0a0f8c4ed89ed13f20f0406a8261078a4d6433392cc89df28a431889de87eb162429e42818cda0c9a057ca11144e46fc27780af050228b499680ad1a420f8c38d89d707ea0e444ff4281918646fa057ca2709de02bc2388a2d0dba15743258a1f13a2285c05984a9033e249a057c4ef265a44f405680af144e28bc51688ef12564dc447e40afa65a4d1402280ad227a0e740d184ef0e3228bc5138a2d11fa0f14477910304c202bc96685e9220e4674098828111c2099423b48fd87c614cc4fa48ad8d82281a277ca11237e1cd4018835309de4dc43b983c3115a28ba277c3530e6a00c41cf9347123613bc456c8ad11f9246e515913d123627cc49089fc87eb192c2ae83f50cd6285a47ec9db142a27e44828a04915b22b451089fb140e285c47e89dc92571c6c516492999ea431c8ac48ef8dbe28b42ae8a271442277450b8a1f11de12a444847af8aba1eba493c45f0afa4b8a492ca0b03962772491c66d07e9247e336845f123d248614c8a188a671574325835101d214ca48fc0d924590a662c28298923b191c5d3491ba27a278226dc56309b5245e1b382671b79109648b84248e2f451c9668bad10f507960f287168a5735d429585329233141c28584b12376395a48bc7ab122d10fe7329029087e410a48bc60b22a60a92461d13d145d22b633688ac815f09849669107221202bc4618288879b068c1d383cc82d719340b591df0209245611d937a870f0e1c1c28b7485d30dd41b382e892274a3c6014911959619c4581490f8c9e3192486c1ed1f791c863908b1e9217035462349099576194458c490384260952480ca390c9628f247fcaaf03da) (q (ReplayFast.packedGroup 6 0x31d453e8bfe8503056c004828102b631d4004829583962b4a140cc7517cd09e690386ee82b705ac5e9800904da09ac06b815b02d60d0404e8719162205ac0698c251252334a136ca7704d705ac67d415b801207a423583c721fe035e0b58bf881871ca438f8cd8810b10bc0424021a2320eac2ba81a30e21002600480d7004209ac58f8acb0e3e030c585914d157a356458140c384d6008458f857f01ae002438f88d31a62210c86289110e0d0086135826d01ae00848a688330e322c5c5658abd07d62c0a010c26b001209b406b84e3162e0ec45658b0b0e5212a401080c315de12741c58af881872c2c698884b0f2621243f585590d4a056c30e84c102020af41fc91e104f22be40618abc84db05ac588826b8396002210ed0d9036e047c0a680bf02a2064c034893283f705ac06a80d3178507ce0b58bd2804705ac983400980122b2c00481fb00462f640f980d7227a2f741c88b6b0c9a1e745e241f381ae2f6485c913d17ba4cb40568bbf07c62f12011cbb3001307ec0048023162e07cc99680ad227a263406b8b1f0afe087458541f3962e42e406b839103e615fc4658af883e744f458f402395ce00260fd826b01ae07cc004913d073a33645ce80230e324c9c61589051951008e6ac8ca88013035c0f9934502224cb4056913d131a160401180bf00a2087465e871b093a002210ec6a50ab209b410e8ba084db09743794023a65a02b489e898d01a616040d0839104da0a0433688cb0e36008c5c4835d0b5507ce4c690b9052a32e489e8559192633640f98ca8852b0434028932d017242e49a28111023602b489e898d01a616041c8826d050219b4465871b278a0024607833b0a210a0689e898d197909b62c0821d0ab212a436e8c970c962244657426b81a607ec2b480d70dd209ac39c8599105a03840f085771e1109ae06981fb01ae1ba415d858b04d6047c8a690d90502198c6fb826d1e0e2dfc3288c3885031274160848701c213747818eff221610f4782426d8dd2198c6fb8f070c9a192c5bd426b81a6035c37482bb0fbe19949c242318ab212a43b680ad21721b7461d864b05a9087646c871b09e907ee0b58b1102d62f4c0b582cd0e32035c0fd898d18b6453410e41fb83f6035a10ecb7d07d6310a0fdc16b077a034c2c081a1059a1c641c886e90dba0aec62e8ccb196a18841f885591a620f1c4218849109e1dc43cb87a122b206fc612813706760a543d1825d173242e41f98195191e2d740808d7b222608d416541e982d6283a0a3c1cb1639035e0a38b1d0396035a0a3c0d7028e072c56541a98e5e07a20a3c0d7028e072c0d4857f03f64e343238ba9162d07ee0e58c0702224ec41d5932b070a0aec38c83b516162c5c56d91a310ba1d4c6738463063e2abc0fd8047157a0aa494280bf15f107ee86f810c8353035c0a381cb057606a40f48b1e83531cbc58f414782d6283c06bc3cf028e07ec2be8bdb04d60f3c0a381fb0afa42e41ce870303524c9c07080e304da087458c8abf01ae2b7469283b6843b09b41df8871278a306c5bc8c2d0cbe12743cd8c0b0fb2126a0d4c3cf028e07ec2be8b1d03f60f3c38c826b028e15f485c857f01a6335c0d48b9e83f705ac1e78147217209ac2bf81fb199a2c4c5ea8b9b059a034c336825d0e32008a0fdc16b0ae649f4088912b131a1c0c271821d03f62f4a10ec6e1034634549c684810d2e12d20fdc16b21721c64588816b0afe034c66581a91731051e1e7826b046207ec5ed826b079e08c40fd8b1d04d60f3c11881fb131a0e74069821d264e051c13693c5182a225460d426d8cda19c465541479976051c60f421d84d60f3c11881fb0e32325428b8cac83f74d14996898d05761cd45d3800714fa1a6407093c9267a027410e818f03f62b2c45e8769165907ee1368b0315b607ec557426d81a61da45aa8905167508c60b583cf131a09ac2bf86df04da32446668b1317aa32dc2ab82cd0cda06841e080d309521c649e793c50502445442a8859184e1d1c3b0879907ce11b4077829704622d7a136c16b131a2f4c0b58b1102d6323c0b581a1059a1c646038101223202b42bf86df0c3612a42ab8ccb27a614ac42a86470fd209b43a3461b82d632d2264c557112111ae0b58c5c879f078413542d59122311a12fd319079d0786573870318c62ecc069866d01c205060718f088013034c33693c501a60f042bf93d30cda216442d80230dfe1d843cc88290eee078412f893901de0a5c34681bf00fa47940a0800884db11ac264426b84da09ac16a8cdd0d3e15f639a83e485ab0e74860861a84d731a413682d515d62edc0698c6701c2038c1358f0885ab05ac41c8c5c84db194c136861b19b909b62be87190ca64e3488c826d073a1b840d18c07264e345416a8381078e0aec0708867271a4464136839d0dc2068c60393271a2a0b541c083c70d32263499e93c9013a08740c7876916cd194e63487170afa1c6438482bb189607a688c93b11a2a4e342ef85750346162c9e492f10d7207a48c788b30ca51c260b582cc8afb1c24393872b0af9186e89e86bc8afb2634070857d0e5a2c845ef8c9919b632fc43380e303421ec430d472da27a1282395c0e10e42219c25087351e1d1c869ba87208e4f31a438bd3b101c215f42508d1d15d62edc62b8c3f18ce219c07181a104d6186e254855708be) (ReplayFast.packedGroup 6 0xe9c2b4830d217206dc3b685890eaa1f94370801500120d4c0d1849f08ce446c211808903aa116c0e082068013008c00493cd01f9050e0b58c2481fb05ac0118c7519f5008e004802301fa050c0a38ad32172053489e8bff18020f045b88bfb0e3619349d28bf2828f00240118143029a44f407e814715a611bc5ff8c0116e20e545f9879d17f5051e004802302860e741e293450222046c89e932d14ce263427181a304c229dc8819371031e1c6438a86551292442488392990572105422d886e828703f414a8be681fb002407e871902fa03f401181c5028e050a0f5cc69188e2e0461d87df12a5050e38c80c3028607ac39182c682874e343239119015a4ec4601851b15ce31ac62981430b021b7c25482191866144c27b87f10fa6043c1f28c3a84334ec4629938d0c8e4464056849d188e132461d4147804603f438c81c50012051c06141eb83962c7a061c1eb0186318c38d8c6a83d7335c66e81cd8e4631a20e2c0fd0e3220cc0114147879215a40d183ab276234549c685df0d72125413083e5122d03f60118009028e0e744c68a67268a44f4080814d039a07ac10c80fd038a49a456d834f161507160a3898d00120e740118a67039a44f40a681eb268a040410c80fd0222046c99680ad078208740e282311972307432682c484630e4435285591a6209e44258c2b0f26193408240fd87222cec07e8b58843b0e4400483c504c242e4881831f0e2a0bdc3338c2b216a304a10ccc31197a0d645b341eb963a2d94617832319b9073653b8146838b2e745c98d31108643149bf8b90829b263439a8ba7000e4dc42d14147829a051c0e28147029a300c6358cf510b61ddc0e68ae6838b072c58f83b515b5051e0a680230012138c0d4858b028e047c8a690d904da07140e58adb162e2af4190864d055207ac57c848709b907161368147004606a486c80ad036e0e0c8a6811f0b16053400484e318c62e0432681eb09ba0fdc24381c5187507ae3519195109620a4345866719aa45fa0a3c023035205340a381eb03962c2c698884f0ea60acc56d41eb804605340d4814718a634c44218ae70ee2300c0e6c90b22b1051e0a38c68829b008c004814d03d6073410c81cb162e2c7c5858d31108643144328b0284330024011814d03d607341c88c6315ce314c6358231170219343ce8c4683d70f242b493b1023e06dc86c873906ce166429f84d923c6179435a91092599073610c8385029a008c00484e3043a2c5c58f8b1d2232073402381eb04c5073658f8b17070a0734131caaf0656098c581421d839608660a680230ad208649d8811f21b21ce46368c6515d2166429f84d91892121c31e8c3c8433053400483c90046138c6348c6315ce31ac60393db223216041e0811105562e0402381eb168607b485682b7017e08640a8821d1eea063c941831723850ade5c08c3b12ca16b2155cae7217209de61d863d188d08761e492131dde0dd415b883b0e2907ae00484e315ea0cf40f580bf010e484c77786a90d9107ae0048af507561b841e4856909c6068c48b8dbd0a7a125405284b50b2a153a0e6c3c9276a47cc0e6414d804615a400484e3035209b413b82ab023e05348a681b721b220cc1b2836703d606d410e8663059a2e745b08c9306560aa2166c2d50c9a2434165c1cb155d0aae13b82ab058f072c58b42ab804609b413b81a90cca0b342b482d503962c2c35282ab036a23fc7e042ab961615642c586e300120f242b484e30346084c19e82cb0a9e0b1c1b283672426457c155866711bd0b560e58abc859b162c3718009079215a427181a3074e0984086876d2172125400b84b50a9e4bd4966427784da008c0d485690012138c6318277023e05348a681b721b220cc5c0836506ce19340f581b516860874331890c84ef008c57385810342318c13686dd0b1606a437185690012138c0d1866518a61f7c13b84a90ab234c45c088430ffe11742a782cb036a241c5a142cb95ea084c19e8e77096908760db836721b205341e48b0f043a1c54362883a858f15a499590b30236460213bc76d217208c40568c3707ea3102136c0230352051c01181a918d107ae1e48213067a437c73b83152162066c05f883b05f60aaa011c16b00462fe207ec6a50ab209e2011c16b00461ba4135898d0cca0fc4004839d14ce03f47738297120e09ca011c16b00461c64166402382d603f4136800904d60e7453383c503d60b1c2b9912b24fa02b4080829702b618841c684e300461a7c38288550f1e1e7c13981ed04ed0b1e0b582cd055b0b8c39b8021180d07ae07e800904d60e7453381eb0d7a1cc41f241eb82d60e74773898d0e422d7c5cd86630dd60fc4332895e81fb05ac136800904d60e7453383c5131a068c13090b9092e440c9b8887b05c60c7c38c8381055a03f416a93750596164c1f883910ce61c3497a854f0aa21bbc42487a1058e07ac14484770fda005c8ce92a485ab098439b858f180d0b2e9ba86bc84e705ac5ae414587220f540a2853104e50aa632880b5114a4eca14bc16b17310a0672390af1dd509f639f870882b705ac58840d3816a193c2ab93ab11221f6c1af879504f90026004815b18ea2e940ad8c7500120a0489e829715a630045fd898d17ea156406983510aa62fb485c8b70852f056c140913d18ea002414b8ad318022f944828bf2852f))) (q (q (ReplayFast.packedGroup 6 0x8560b58526841705ac28f420782d614a20f5c16b179507860b58ad883b305ac50441c982d628020e0c16b144906fe0b589e6835305ac555419182d629320bec16b194905d60b58cca829b05ac509414782d62bfa0a2c16b194504f60b58b14826f49c4872410d80b628fc0e98aea81ff05ac0eb80ae81df15a4876800e81a71b943738024816b034c52080b51491034e05880b31645031e1b192b4813f05ac52e402182d62a4a007c021013e01ec007826b00120d4c2c485690b321c64011873901a6043406380ff01de072c3bc8b1d15b62af456983af06420512077c7df15ce2f9c6298b81180631a462381a107660e5415786dd1a6203542c288431092212c3b883610f421d840df80ef026e09c41f48194821b15a425590d9112e11fc3ea40ff961e15a40c7834723c242cc04380bb06ca03fa069c8a110421c02063c021093d027e00483530042086400781c50046003c004835304d6008404f85890ad2166439c80c70e32034c24f8217020208c2069c023001e00241a9826b004208642c485690b32199438c8c6318a62e04634864d0ab205d430a8206818f055445086cb0fc50086007826b00120d4c2c485690b321c64011849d0042034a04fc00906a609ac0a6800f0b1215a42cc8719018e2c3c24e8217042a086408081530cca066418f810d0c66256c04f813c821b00241a9826b018e003c24e8219021904f60a38be6821b19940e2820681a7043406940c7818e127a086c1cb163a2be45818d851579031e135800f00120d4c2c48021018d034e23281ea818f19940e28076813f05f403bce6b01d63c2a010c11f0956317c0c884470a09003e1358c07001e063c06393b1223200241a98023022206a4010848b017e20f445893eb010e01a49e484df0cee0a94165813c804309ac603800f03120eac88c856900120d4c0d185890dc2008c9ed91810a9e12c40d48599071236f4051802104be127c22789188043008c1358c07001e06240c7838922321b841d581a90ad2031c6de80a3004214bc24f8023020e191c00483530b1215a42cc87190346024422791550a160c2c15284df027a234c0e5851915522ac49d18aac8043008c1358c07001e06240c7838922321b841d581a9018e15a46de80a327624f24978849f00120d4c01181a30122113c33b850b06160a9426f81c8801f00241a981a304d616242b486e1004644649ed91810a9e12c425380ad180e06a49d883ab0b321c64007861503821ae429786470916246c4ad8021075a027c06986df00ee32e46548c9309922c5a03bd3a503b230641908bf2801f09ac88c85690756008c004835300ee14bc2458dbd0146162408383890c8e301c086818b03461b849ed91810a9e129c056804703524ec42cc871922aa078400783ad013e034c10593a7058d082e0e58b0281a70e1c64b8cbd163e32bc5d080d319b107669d2868f105e1d4c1d081cb1569027e1058c470dbe4e945728c390992314203bc26b180e04340c593b1075644642b4800906a6068c2c486e100464f6c8c0854f096219a40568101008e06a42cc87190d461bd49e492f1043a01dc44c82ef0cee027c16081d90463072c11d8ada83b3311c6318ae718d619ac06a83271e62110c716409f863e1c6404f823118562e740ec8bfa846308c40e5823b957a0764569423198262f945bb864f2751027e6318b8115ce30ec4ae864f1f2e06f47914077980e00241a991190222162419e8677093e0b0405f817300e201dc15291c3027a10fc0e5809e843b09ac9d8800906a6068c2c485690dc2008c88c93db2302153c25886b90b321a8c603810d0756129c080804703521c6424e9107071236f405181e1043a08c40e58abd162e2be48808b0283b30e340ec4231870e072c56f81d915a908761058c6304ee2b9a105caeb17d2315c61f8b8518ce312c1c680d283c30cf4992820b2386072609e81cb154e2ac45568aa922022a7a09ec1e1168904360048353033204f40e4849e818f00241a98c0703120704063810c8433047c6fd90d918be085c4a64207840e1bfa10bcb0f032649e405d8774842b15cc05f801f042e06e209ed11927b6301c088874d014a4ec42ba86e103460664280813d08b5081e8298e6b088641220d9c48725f50436463910d1089031e04888a2801f003c06480a310d901e60b588008047008c24b800906a60e9c03c8261078a299c53b937110f602e43ba8593078a21cc0d99107221204340638328821b068c1718737021a0e020d9c58d0771043600884c3180d01e60118497217200241a98b8d021a054c9bb849f00120d4c0a98017002a446c21180890e9a038403c414d8222053c0c940fd861a0e9c85981b30f9a1f7203cd26700f1008e1d3800906a6068c13585890ad204340db90b9061a42cc0a9814d04c2008c038806527d6142c283854709620bfc98c83cd1132075424f4023829a0984135800906a616242b485990e32043418690b9074e008c103816100120d4c0a9801703461ce486980fd10d9081e0a98017002a16242cc911b08461d3439c86cb042a0d1a0e2c7df02fb072c3bc414d84d6008c2b4800906a616242cc810d02a6005c00a830d2172059439c80fd093e038421180890e9a223c1a382430476218c70f8ee51e0223dc782414798a631a41a78c0281fb1b2c88d849e804700241a9826b021a) (ReplayFast.packedGroup 6 0x1f749a041a5834e06941644477a68211d629c87dd266e0cba237c5890b32113c8a4446588ca28c20a5c66b029511b60e983d488d73d8c0d58ecc88cb072c523444380b6110a094c5630251118e7f08fdb07f23f5222ed08721420fe484c40c58b1203149b7438d871a016c1c6844288af2b8c0e98a36888728ec0e98ae687e740a481b83f920850e9e813843320490e3607780bc8643198c7578ea71d763ae41158322818f0dbc1b180c6856f0cec135427d9fe63fc41fc8fee82270e9c13e40bd822602f42354113868202e49238113013e0d040c7898d180e199413b8fc082270d041c640bd831e0adc1e8832107e6002487692af0b7614e429b810f022602f2220d33711f110fe83b906907f241ca217c42f0c3d08662178218842b10bc10a43fd885e0ff2201c42f08050ffe21783fe880310bc200420b885e082a103c42f040d1076217841c883710bc20d443d8c321bfa21dc4410dfd10e621e86fe8107020c37f407d80fa1bfa1fdc3fb0dfd10de21d86fe886b10e437f4433886e1bfa218c4350dfd106621986fe87f310c437f42db88861bfa118c2db04610ece8ad83b2875f10dc1d743f584c2245a1cacd77072903e62c480f8841f089410743f387a2003a1f8c4fd0cb90aae2ed82aa85cf0efc173414b8afe052a1f5c5db126103162b18589105612ac896860f09b2457400580c486f70fac1bd8ee305e63c6a1bdc2f506f50fae76d8efc87d344cc47286fa82b312ac43091f5029e05621eeca7303862b921eacae1038629ba1e7c1d30396240451a423f847e13ac2748f8a85b70b6c7cf84f121450d7e22c835e879b3e1411f84ed207d0c36130839b078a0e0214cd311051508c67cd908b09da426a0f5c6430a9d05f622d849d09a904ae2c4830c8103020437f411d944e285c99680af09162e9c461892b118602bc85c89ef0cd6160c4ee83c101aa11d488a891d1459040e0958102821f0a5c10e815b04d60d0404f83ab021e04746468230823b05d414c817c821f0d0457686510682126405683a3023a348442993b3109643fc64687d706da07ac08792730c621bfa1e5c199015d0a16142866081ef03dc07d816e871719b4546416f83260e2a0b6c16d030605bc71d416d9f4205b474642a3918a0a8c16c43c9928609621dfc56707550ef6000916f25d60ee623d911e876f092c31943b58e321c221d9d14124b60a821d8c4190dfd0ebe5c791fb0bcd0eb665e86a5180105ce0b986fe875746e41d3cc73013d0e861fc86fe872b44a4007438d817206a60d4827282af055c478438b82d202ba1c4c4670c7e25121c3c4110f4e103a062c67f0bca03142688461082109be137864d107d0e1605c829686d30e6c9b392970bae0da205cc0b9013d0c9e8e182728173125c011800909320d4c05c8775098d031e9be80c6838b1de40e281c314c907160e2877917f62ffc13b913d18020e140118b71064e19343ce8bf2870b1de40e38a0287072fec66b86a5197107ee0fd815a86f70be476f437581520e0205ec7a501790ace19b82b28157099c9e880ab0542441c884892086d34b442dc43619292182a1afc24d0c650d7666c935718550ca61948b6482cf23ec0b34359963e1c6c58e43518d6e2a6a1a7c5a927f90cae15088ef05490ca65ac86a516690c9e1c8893a86470c8c1938b2716a50c9e326864b16450c8e6498b250ca22d8a18ec3c906390c8624c800e85c71b841714315862a170218bc0c320990c56340804d22590c36935859885ff17bc2f985f5202103e63ac80f926dd0a5625d829485f719642da42e38dc6030c0b041e58796079216dc4e909d63e8a16ccbc50cd62f72166cb3d168a2cfc5a08aa5123e2ca2165d391081e19fc3da42c7895612cc09842c5889e10a2151c66d0f65073638d81cc851311e4902884083f3411c493822083530a5c0f680d6832306440e181a883bf2c5c58e864b15f1059e529864d150d04ae4768ab30c9a2bea081c90915ed039652a88fb15050306467837b034e069407280c1113e007c032806d033a191c1b481a327ea0a240fa812b02ce0394060889f034a069c00f806f00e201b41bd8369078a0a8c9cd819d0c8e0da40d185430a92333c5d3924d221221442878471115a3702060c369078a0f6c0ce864701ca0dec0d28369078a0b1c45b92ad0512030447185a103be1c54036806f020607e416c8d2f058a059c4f44103a55a03040ce864706f60da414481a50346152495c812b041e0b6c69b810311d50b1e0d380dd03464fd4467420f8e960b1c00581de81cb0b2c37f80e5059a0d1417140e5859a0d141658633067606940d380e500de491400f803303be286c024887f041d0396166834506820b2c31980e5115634cc95c874a85c7068c16aca5103862aba166c3c506d20f6a165c369078a0f6c0ce8647034a069c1bd83690346227c00f807105960a248e888ce85970d141a081a5034e0b243e742c78e960a6c162c95719d50b0616c81b485733a4471e84eb1d110ade0e980208567002408e854d06a50aae22b8043082505fe0bf826c855309040494295887a448c3db41e78796079c9df416b82d623f2057c16b015d09e60b5862084ef05ac1f8427182d60f72136c16b0f75098e0b58a1c84bf05ac4ec424382d627aa11dc16b158d08c60b58bd4843b05ac647421982d6148210bc16b0a45)) (q (ReplayFast.packedGroup 6 0x13ac0af8f75051e45d2008cfb90b920ebc7e180630be61bc420e87c50f961f24898878d103a0ff43db920d104612dc7a182f11f820b741a4812f0cca0044614405188d2025422c8fbb089e3edc2f9818d0f72338c028815f083a01840318f75060a3e920afcfb909d213ac1848fc280a302542278fb71f72014427184eb02be3dd2028c0950e1211647dd844f1f6e17cc22a8fb51f721bc420e805109c23d0c8a28262831b025422c8fbb08aa3ed42e48fb907fa1edc25b84b91e8602667e082dd0d7d02567dc80951f6e10cc7dd809906be3eca04ccfb9012a3edc2198fbb07f23ed42ed910d1f86010c3128fa50bfe018c17a8099241a084411290af26760a4c77240999f7202547db84331f760fe47da85db221a3f0c27482ab096e1e248b08185042d025604c806b1f7249d43c1933708523eec2d28439012a3ed4415850c813310a44108fbf1f7218147dd84391f6a22bc7de868302e902567dc84391f6a010c30a80950131026e2d28428812b01ac04a9153031a094204cc0671f7202647a1827301364acc3c184e302ca3ed414a8fba84e7019c13993291f6d09ce7dc83f925663ed20a5c0910061042689791c28057060c7dc40279f7210d403d8fb906423ed41c68027044a0eec2758f750ed6114c8e140279f72009c7ba84eb0775009e1c683211f6a015c20b807b02ca3ee46b58d6f08a63eec13985f3093a009c2f2817d1e8600ac0428757063619f4671881d05ee107420d831f09c6139427380091f66459493286091f4a094c3698fbf1a3a052c89a8b63149e324c26680ed0211009e1908fb508a609cc24e8fbb0be6015c0b28fb91f82171c4118817103642fc6719161004e00ac014841d040e3d0c7538009096e03cc0c5848f01962b5c09942f785e20c4417b431f863e0c847da841700f63ee42298fbb04e6208c24e88851f8109ce03d8fbb04e6015c7dd8fb9077613ac7ba84e3071a01ec0b2818b1e8600ac193822504a60214932831b1f822074411432780f61dac19343bb86423ed402b81651f72114c1dd43e9a2c208521ddcfbb0be608541d2d28d08390e360b2838d1f710c860b28fb9071a105c03d83f708b6180c190802f00ae05947dc86d91ada0eec1128629110602147e087570eb61a546719161004a0fac8cf841d04323e942fb84b71f7e1c4c35c86390c82159c1d283e90616471a1f5cfb909c613ac36a8f75067a0c4459543bb882e01ec1fb845b1f7248f47e083a1897234b43de9161040d0c8620b807b07ee116c017805702ca3ee419087b90f7a1f0467191610ebe20540428fc3044a180c8bc8fc10972081a184c3091ee90e361388fc28643105c03d83f708b63ee46968fc102ca0c8411285d91f7218b491e85b11f8613a440a87c722c2086425b93c907561aca190cfb91a5a3f04017805702ca02143ab8ce3102a3f0c1da84a11f8a11a420083ff0b9a12dc40f8fbc85ef48347d242739f66096411c8272843b186c1d0821c84b70b6c35d8fbb07d63ed207fc3d104b603bc07f425b839628d209ec1c1038e04f2100c1c702b506b62b4800926820d4a0d0c1c31509067e15f81c48297018c2fb867d19c63504337841a82130e5c2ae845f0a6a14b43b783f7035a04049434031831e02f41c6934507220eec05e838d018a02240478341031e4d1419d8441093a1164084847900622104144929f1b524dc410080cb216e0c82084c459089e063c12d849d06824d140c6833b063e222c084819f0342070c5488a8f14da2a745428a8b0aae117c0a5419f94762c7c5868af916162c0c0cf86df0afe08c4059855f0952117c34492e28213096c15782f714762c7c56d8b0d16161b040848f7285ef070c5488a6d05ee2a72220c3bb018a0e341a0818f017a4d140c6833b063e1c6439986f111160abc2208b1f15b61b048258f8b09d6113c81f4441a68a110417b81c3153911060e18a6c877702f41c680c5031e4d140c6833b09de1274237849b075b1c640efc39103be070c54e8a850c7a2a2a0efcb1f15b6077c9698b028723122c58b438f889e142a12dd33f08aa14fc94340c5871a02f43198495092e126421e84ef0682063c0c6825b0cca126c9a282af071e031454e83ad197a04247b742af94ca070c56940c5831a126c277857b0682063c12d8665268a0cec1c783910e36031451d8a8f14da1adc0d083c11a620abc853844110860f5c1ec934310e50e3e58e81c31535096e2b1912d0956131441540c589de0d0419d818d031e1c6c0b080c50cca096c60e81090d4a3dba12dc18f031a1c6c0b080c5071e067c24d84ef0af60d0419d831f07760abc9aa84410a724d041eb83d910e6096c3d1885d269e326a220c18d0b12110428340c58b12158c06288930956078c26c4499892e063405e838d092a126c27785890682063c9a2833b063e059489c8b3514a22cec5b2871b055e12649aa933723ea2d6224dc47927ae208429c832e893316249b7832f09322d6224bc38d017a125427785890682063c9a2833b031a0c7c5fd8a951856335c1578497266e4dbc1978cb9093314e49aa87192681125e9a28a9506822fec277858923ea19941c18cb902123d6224ac38d031e02f49a28481071a02f424f856527ae222c93a8633031a08c405e838d031e4d1458681c3152112064aa84810917070c54a448192aa10f40e18a5088ff) (ReplayFast.packedGroup 6 0x1aec7c18da71b4a3bfc7f7801902e208a488685a70bb240bc01b8f51002e039c75a401789f213fc302915d002e005402b922b263a1224057805b868618ca02bc47d08cd0066016902b1f063fbc81885cf04520be42fe80190f0e1e248b5880703e204d436182bb205e1a4490740538052454c96e92d70056015c35d805b105601849738f831dfe3fbc029903080c320ac25b84e30516018414b80e724bd018646a8eaf1d7e3a8c00c8171012a1e2202dc0290056015c302915d001600548a992dd004e488435d802d096e138c8158f831fde173c0b88061045202bc10b8c5f0fee45ac0f786ed019a3ad202bd15325ba4b5c6758ced00ae13fc02d806125ba38d496b8e1f19da33ac302915d002a018c9158563037a056a031c4670b4e4432030c4ab27f61764886405b8772188a02bce4f1c6a387c736882b00a70be40a2815b0286036418e81f2805f1e343fe402b88a200a6014843507f2397c9738e1300560ea41bb84850e8a239c0938e6d09d212943ac8c8b01662a42015c029086a0fe472f92e7004e399c145843507f2397c9738e1304ea176c9ef8e690bee44345ce862b0c6639b4303822509d2393c0f780630ef619f4671841f041900a673086bb204a4b9c0768eb6804f00447208fb900523dd40b8805b1f6600ac7dd8259047200bc17882f31f4a4914013402f8022390402d8fb300563eec11c8fb905b600a47ba805302e200bc04287570eb619f48b09233042a3e9427184eb22823eda017c0111c8200ac7dd8fb905b600a47ba805302e2000c0178fb500a213ac049405182920852015c0111c8200a47ba8fb902e200ac7e182711f6e11347dc80111c8200a47ba817100563f0c1388fb700b61aec7da9153049e4892015c0111c823ee4015822501320044720805b1f6600ac1168fa5044a180c7dc80291eea05c436c8d6d00ae112492289591f6a0c3c01783a11f82176434a85b3243212dc02884690795015e7dc80111c8200a47ba817100ad00ae7dc80111c8200a47ba817100560184013cfb7004e27a2030c02b089a3ee400880991c8100ae02d80111c823ee4127802b1e86022c030825a80af015c7db402b8022016c1278e4100523dd47dc81710202065c057802b00c300447208fb90db235b421a86bb1f6e3ed4241847b245610aa02dc0111c823ee40308fb700b60b6c35d8fbb1f6a4b9c96b8ea701ce3b9204cc6bb1f6a01849128fb680b701847db844d0022390402d8f4300c23edc0148f751f7205c47dd826d088e3ed202dc0611f6e004472080291eea3ee40b880991f760b6c2238fb5005e17241d087ad1f823e9416e81091f864a0c2c38215044a1fdc3fa924522621d9c1788401000a11a4057833b001e016a084c0991f763ee40088e4100523dd40b880611f6e0b6c2238fb50f5a3e941d08fc100a604249328d5709c60fa43ad4109844a042204cc0611f6e3ee40088e4100523dd40b886d91ada022c35d825b1f6a176c464804d08f63f0469584131f4a12dc26984ff1f864a0c34985fd05f2085c1a686c2811701842268fb680c3004472080291eea3ee40b8843500af009c02b4029802239047dc8061030e00a47d94061802239040458fb7004e3ee40308fb50d76015e057802b893a273a014c0111c82022c7db80571f7201847da86bb00523eec8be8fa50bfe026420e87c700560fa204cc0111c82022c7db802709c6057c0ae408b9f72004472080611f6a1aec014844d1f7501860148fbb002239047dc808b00c102568b08216811700a42298fba80c310d496e8fb6805300447208fb90c2a00a411291c304721dac0158fb31f8649741388fb68053022c0308099103a00a404a4099811602640088e411f720b6c03091ab0b8a12147de4099802239047dc82db0be6024a014c0111c8200a42438ea6812b1fec18d80111c823ee416d80951f4a00ac10a808509c6450402b8fb6805700440158e40812b00447208fb905b601540c180848117018423480111c823ee416d8fb5012a026401785c9231644742004061802239047dc82db0c2a022c7da845b012a02641478f4300c23e940c187ac80c300447208fb90c2a01847d98259030e49140578155228101860088e4100c23ee204cc0111c823ee416d8615044a470c11c85791f65025630a80111c823ee416d845b0be210b47e1408b802239047dc82db0116024e2238fb680c3062c030408b802239047dc802700c3060c0574051840e44841ff4011812a3ee422c844f08aa3eec7db8fb500223ecc0bf8f4300a213a4275808b1f863dd48eb833080a33ee404a84591f7600447d984551f6a113c7db85f300a2462c1128d551f4a05fc7a1803f01260cc40b28f75042a01841d24051812a3ee40088fb3103645840c28214802300447a18095089e3edc028808b012a113c7db814b00223d0c01f82a91f4a018c22c8fbb0be610743e4881d0f8e458422a8fb51f72082c8c584b70972089404c408b9f72138c275808a802302540a58011093a02bc0bc8fb880a302540a58011093a02bc7dc8051012a113c7db815f05e2052c22c8fbb0be611547da8fb9007e0aa47d28063083a1f1c3e591610f1a4834112820b096e12e404c408b90163dd2008c09502960044250405182f23d0a008c0950e1211a422c8fbb08aa3ed42278fb70be63ee40288225011609047d2801109c6)))) (q (q (ReplayFast.packedGroup 6 0xc0c19580e2832f05540c2892e830f42ec13541778e124f040c3833702ee19920c3d22702aa11da0abc1572682055419b888d0a161b1c309871d093e061c97b8738830f0bec173418582aa184c19b888d21ca04020bbc567268105a62c48155067639648fa81990c1e0b120a2c0271d32235411b8db11d71049e04089ce821f3d4c1fc8f5082131cd407740e598ea008a053c0a7004d037e0b481ea803b0e6419f90bd03ea0074350934c81b3037c06c810f017209aa06cc0d901bf4abc8dc40a7837e07240f68242812708fc1e6407d8bc60a12036c60100c318cc00b862a80af03940e1810280ab0f3c03080190c9631a2008c9f70021013e08181c3038e039408f80ae802f01540278629093e11a425180170bba176c2ec85a50b86015c122842904f9015e112806d00ae3be40758e5480af015c9d092dd0d0201f47298e5b1c3a38cc25c81a880fb1aec0758ef480af015c77a80eb1ca501b6112915302f6015c72f84352049015631485a505de0154036807d032e398a03ec055009e09147f9406d80aa176c81340558b4a18a417785db00aa409431485db00aa042402785db048a3fba02ac5a50c520bbc24f8469002e17742ed85d90b8608941fc805500af1aec02b81da80ab169431482ef009e09147f8404f8c52005c2ed85d90b4a08940278093030e0bbc02a8065a09240f41fc902e80ab175c2ed849f0946159402a806503b901562d282ef0946127c2ee85db0bae015403680810d7603b421a8ec91246075c505406d8aca169417784690b86015c7388e451cf6061415f918905e638dc03681dc80af0fe425c8e47224e39ca02ac5db0946169417785d7093e159405385dd041a015473e8e491d0600ec96d877b0cfa20446a08e390522037a02ac5a505de128c2ca849f08d217742ed85d70bb2169c03e805501da049c7658dd91fa641ec02b92db02fe1dec33e8811235e3e54841814507e1049e02a85a505de17742188fd91d9e4b6c3bd87810cfa45b40938177211e3d9c2fc801324c63e620c3c629009e1c640b084a3093e159400b85dd0bb617642d385a5044a061c7858205085207ba102c2051c4e347c7768f1f1e2a01f402a843101da4b6c7948e9d0ef64e8402b867d245646bc7994205840a081c03e80810d7603b421a8ee91e22346c74d8f1d0eca015c9d092dd24560dea103ce1b1c46388415f83f9097206142cf8e2525ba38620c3c6290b4a005c10281870fe5075e22181cb03ae03bc4ee41db8416081a0c3c5d90bae18a4251804f10c6024c10280170bba176c2d28429054a07cc0ed870f053a0a846ee832501de110a049c6290946127c31480170aca08140d880e1002e17742ed86290b4a093c214886303dd013e1028629002e013c8c98093030e308c07040a7814e028424841878b4a18a404982ef009e128c2eb85d92516176c061904120660fe40c340938c52013c00b91930946175c2ec928b012602740614093840a0a942de809320bd013e31484a3093e15940278598841b39d4832843120d5082e1058e8107f23a1a105c4350d7641fa103d081212210c474741f3a02e40641fc901a83df3c0c77f83f91e0107768d9915f0921076e8c987390a5e0d8c87a41b1878a4f5c1ed919321e906a60de8b0a824f464c6f4870b0522407c84940178bba18a42ed824d002e049c96b817a824f005c0939034832f10c481a418d9cce387c71a81bd0205061e39c831682ff1c642cb882482cf24c426985a502ce00548ae4179837a3e720b8d0a520f23f9c74a909d0ba642a2073d32902e5033606686bb01ce3c820b4c3750a9d00a60148b5a82cf169c204846681cb03940b38a5682af027c0ab90bb1395027e04f8155066e11d40cc409f82ae027a0afc5370a72057a0abc5730ade15a41df90bb0566076c158816902ae08740b841578a6e14e436588a102ae14220b8c73b0b7e42120b4c3a304fe1d0c176415f946614120adc3ab0d7905260a483ab001e27520a4c1f3029222c49c691b9078a1cc41d5898d14ee00246038c29055a044428a911b094505261d5802313a60eac011835501b1051644d801309b9050e0a189ce825b02c40964143823a46fa09ac3c504c20e6c8a385b9259a03045d690f9050e0b3c48a412f88f6134a096c25d0ab5049e7318431204d042621a83f91cbd04061f983a7083210e481a40ff86c648da078c1a9004d036610080ae806b172401a8402819b1aec16d8ecc816702cc78f8f2908323cba059c0b31e3a10e479540b387f210cc79040a5806200f47074099a1fe0e641b6801d05ca049409b40959e5a3cdc20c8f268117022c0ca409385b22f62045d12d2786136a042d19d02650026004835280330f740e5801880af029402b40498092121c8db4063a55e043a030c46d01fe0f52029c4570396070c5384037868600c2015c2d3026500a62cd8b3a8037074c527401983a628e200bc0292742138c01492d700561814013915d25ba002c02992c50032397c70f8e35002e38c40b484bb01e2085c3fa876700b1005e302862b003218148ae800b258a397c2ea803b22a6393c96e8e351cce33b4675801503ba169c2ec8e6b097200dc02b801b1cda005c9158165036204b200dc4b905f217f43498135106a44c4418801b0c92101201bce67114e384c13a8b92803318148ae800b258a454c96e84e325ae) (q (ReplayFast.packedGroup 6 0x1b8437180bf01860f4c3e181348187008437186e10a8214ec87040bf804214ec2a0837f0a96151c2cc80b10bc2008437180e301ca02bc0e385191b7502f68b191aa81630084058854106fe152c2a3853b0b3205fc2f080b9029633b407580ed1a32343443491b281774d2c222407d955e01f45b040b98042150429d8a7f0b3102c6010854106fe152c2a3853b0b3217848de80ae814f0d440e240a388b605ca050d1a1235501fe1e190c305050176013805d117d018e43b929080bb089c1198e4e808f0b6c81b40218402273c135870900421cc403f805d068a0e7c05c8063057612842b893bd01e1008602380a10d7a0084058826b00c60aec1da81750ac20e4c326884b109a1e4c3a8810504f6185c15e82c304de0d140c840a1870a09aa03fc26b014605d2023c26b00c60aec3848013008e028403f40a3878a038406140a1931a09dc33283c71cd64c341a280bc81070e744c680be80c707a410080d700c6044c0ec40638402273c06b80b900c600840e180a1076a020c0ba812d052d02861a08c8d0475020e0ad80d6810345c48d5407f8e121cf403c873680eb0d6458b407181c6198c08185191c1501be0048045000221cc012c1892611004e0098025001246e2016c24f04ae012c89b4025804a004c03d802d027a02bc85c92950ae60f0c0c383e7261a0b04053402d80fe009600984a1002601ec03c839d217244ac94a8809004a01bc8a7807300ea01c41638081069600b492082530c7614142c682788103004c03c930d078e09e2038c01301b101be00980d9004a0e7440492952256004c03c80bb005a199408b806f0846049a037c66526de142c2c693e2805b0b1c03d802d00ee4674098848727f500b613b92ab024d009689580bb073a202494a90b90ae6004c03d8079131a4abc08887750a2a06643c582c104ee19940138f8900ee4124016806f00e223347fd88f52079004e03d8079073a4cb49a2913d0ad20114009811d01ca06b463a898d001204442ca8665027a00941eb8345000212742438515010618cc194817301d601c478540018cca46040d18dbd0cc6127c0518000804b004c08e807b001215a40d6813d0b2a4cb49a2804501ca04444c68c75227a01e41ce81a30332248c0a98775017e028c33186650e3201148c0807b093e00041b983c5263a038c03b84b109f619143bc838301021054012820308b6181c01383c901420ca2040c07b0b4a088c040801725860ca401380a1846622fa040c7e118f601f2000c8730a9e0de400080f50a0a113421084470bd6034a009c0a10b1201fc0b2932d268a004c06e81410fce051a009c0810956004c0a640dd810202842b485890b320f5c24e807f02ca4cb49a28045227a01ec1ce81a301ba0b4407a8149242a0fd496683810eba151c282414980f603840a440f58c6a075406986d10d36037a06ed1c502620b1c07a85090b3a037a050c07f00f211c489e932d02ca0574369814d014203740388092829b01ec0a4c18302f501fe03f88810672071c5574013814203740098748828f060c07581811e2905060c188a8827b002419d922680fb2d445b3863d16a901e60238709008e06b41ce83e1078a0f0c04e923f05fa01f42ba86fd180e18bc88c88750b120f941a9815d257a1b4c03c8427012501f6023938d0e12196c32b932d227a039419a807d013a1dcc91f83c310ea127c2c4835302ba01e61a586d30126113c22682d6808f1cd402382910292055c39a91b8808f038439a817507561cc438c839d02820a441e281490c8e055c0a6815f008e009c0e3813d07b6051c03c92d3067207820afd1470c1a17a20a6c6470382053412f83c12749055e39a85751b2e0e520a0c73502ea1cc4061c1fb02d6050205fd12b252a202405d80f3238a007c0a98008813f12cc1974095812a027c0528739004605540cc838f012246c491a40a586761ce204fc0a50046055438e887d0d961c0445086650842486c33d8de9013e0cf40a582df1a5e24cc24e81930c6e09948e183290646416204fc0230e02055404f8836814b008c0aa80a50d961c0415b8319013f027c4ac40a58e6e025204fc09112b5025601181550e12025419d846f03310256011870902aa0254226832f0a724d0204ad18501c61c240708023093a0554061846f08fe06644ad8307128e16f416681cb1541008e01182b704d60f0c02e828306ca3582011c09f0e32058405281550b12165c0c28177111a15349b7832f007e055c2a284b30ad6042401183950366127c0af80bf010e4fac0da819f12aa0254194843d070502560cb8095086605e20cfc4630352067c22e41a9887e3e4478b81bd0ef106160aa8199066e0cec007844282bf18cc19e80170309027e04f93c10351027e0aa81bf035206b49a0847f032606640af809f0d9a45a48ae41bf82aa11dc0d4d3ed04d5065e8409091083242820c2c169039e18aa0bbc33d006105a631980172219029625180a514fa05a40c240a582ee02940c2887d0e7106160aa8665125e45cc93b8184814b128c077817702aa1bd437b849f035206fc0e48197014a4f24214832e8393010c16540a58966065c866803d0266153419e80a4837f05540c9895b125e18cc93b9169279245740b941a9894605dc2c48567093e1bd43978155095620ac9b786ab0d5a1b34402933722a600940cc8461108e) (ReplayFast.packedGroup 6 0x10e47a3402f806a06ac01740399d563ab421c8ea8806b3ea47d6826d1f5d00be01a80391faa00bc7eb4039887212ec7f282f514d100d67f08fe3005f08bc17a8a448037023c319801a8057070c585401b807e00f4098808f008200542718165090241f484584631ed23b4415e84bb02161d8c3fb82168007005401884e302ca025c227845900060624002801b20fa422c7b484bb007208643fb91310ec6100c2ea802f0b9a3f6c9659095057604e40858ed080370054812816509c600c400a8189000a025c2e4801b1ece00e4015900d0bea08bc01a848d1fb246ac40c881b22621ea420184bf21224b2c15d815706660f4422140358b920202015c18902ca138c04b815500620054002801b1ece17243b590471b2217b42d2802b1fb208d4040918c805700c498f80fd2206110a00dc2951ea50016831906b20da0a547ae4003802a025c22c844f004a00c42718165032a0014980802f0056006c831906b20da3e3483984b9042e1fdc3fa91310ece100c01a80031d8601648d98f128057025c22781bf0a8e14e4010850b006206540d2894b061e087c185802b035e0e52017c02f20fa174484c402f8b92171c83f401b89c6006c8079013201a3dfc80484b9042a1fdc3fa91310ece100c01a80031d6201648d98ef68037006c83e908b1f36426402f82f30972085402887f7000644c4201401b8bea08bc05e8f99014248ca002c09708b2113c00a803109c60594002815f00363eac7ec8fdb1f9200bc7bb401b802a025c002815f0b4a072422781bf0962142c07a80250062006c084906320d600ec801822b0bea0d5c839881f20de01ec8dd9349027a049c077805480f7400c2fa8f8d0b860bc441b91e5220e19f4838881700f5057e2278021059206fc2a381c90a1600c40ca80f508b20694012894b23621b2c133830b02be17ac37c8663080e1ce20afc2e1254504260e4871901ea005422780250062059411a810903d620dc03e410983921c64227850b01ea252c365815e80f71a0c217401b812e113c22c9036800b072438c844f00420b240df84b10a8e142c00a8459034a00940188005003641f4845906d1f36175401d807b201e252c8d8830f0d96099c90c909909722c2c64d8cb9129e32f203dc22700be0bcc03d9263041217e41489217212d01ee3c3916b03e24b6c15d86b92131006e0e4844f0a160054012803102ca01ec0ee81eb20c641ac801803b045617d41ab9073103e44d48e3906f021205348388683003507ae0df84b10a16138c8dd82350b960bfc05e907b211e078401d8b3911b61a0c848881f2119078636d8f9883bb072438c844f037e12c407a8015004a00c4178883702be172c831906b1f1a400c01d822b0bea47941ab878720e645ac98986b880f7072438c844f00420b240df84b10a8e142c07a8015034a0094018894b23620c3c36582672432057c831906b20e612e403d8b0a82bf08d403e400583921c642278021059206fc25885470a1603d400a8459034a009401884e302ca3f447ec8fdb1f923ddc01782151f561fd44a591b1061e1d9c17886cb04ce48640028fdd097201ee64d8c89197218f465e4025822e044c2558893112e06e40128096802b045c00a8893256500560af82ab03ba010c018807b03c23f6c7e484550046005404b82810eea01a47bb8fab03d306f411781e883c3078422a81dd0062010c8578f13036603a476141e18556077402181e108aa008c00a90af012e1dd479580691f3606f4807822703d30bcc55141e1808600c40f0823503ba010c0c48455256606cc01190af00d207a49678eb101d23bda0f4cee101d23a920f0c4551c1d02f605e8214805f48cc017821483bb010c035844b012d00560068015012d076e58580d517e1076619180b51d75075e4318768834f02fc0d390f683ab045c030816911a1073e25581b8830301840b488448037006c5a04129830205dc0a083470c1e040c9a4409f838212ac0c481288043027c01041098212008202ac05500410396072802082ff05fc01041b1836200820e5c1d7004107262378020835b06b401041c19cb200820dfc32f004104a6094802083734a1c01041b7a7ae0082045c08b004105f60be8020823b047401041b585320082095c12b004106a61c3802081f303e401041a3862a00820cfc4ef0041065e9a0802083230a2401040ef81de00820c3d13d004106162f08020830721d40104181905600820bdc841004105e63ac802082ef1a040104175a6f200820b9d12d004105ae9a28020800f001c010415fa62200820adc7730041055e63a8020829b2e9c0104149a65600820a3d32d004105069e08020827b34740104135a49a0082098d1e1004104b642b8020824f11e401041178b120082089c563004104462c58020820b1cd401041038e66008207ac49d004103c62cc802081bb165c01040d98b2a008206bc5690041030e2b38020817f159401040b98172409c21d8e6281730b6c21c8e5e8163496c8a082a4814b0c04010407199ba1b04617406f8042151c37186e10a7615041bf854b0b32178405880bf1b5a030c038806f038e02ba037c0210a8214ec2cc854b06fe151c2f0817f017e02c485981b901720dcc37086e306fa31d40db80a500dd030e1b986e706fa1b9437182a1054e441c36b40bf804202e429d854106fe152c2a385990bc2))) (q (q (ReplayFast.packedGroup 6 0x36b48c080010cc64c741e284fb01c6028c151886325f205c45a782590645022e07981170266013402580a309f6140c12c817b11ba38fc540807c810f02140cc81550336067c089811f036e0eb40a040858332054c0cd80f300d6067c08b851501ea02140918026810b1994099804d008a012c5d680a322a6095471f8329090242840668e9280cf0d046468059a3ce055c033802f805e0162033c0e123ce038c02fc8631e11016e15186d30032417202cc8e900b20e2c52c404398261b0464b40198b22070c58683ed163d001609280051fea03d401b80190682439c09080892566017c0e7804327ee13ca021c341073207fc279403782de052c0ca401982ae110a002c05b00321c640b0849f010a102c20481250226001401b81950086019c0f180d908f6121c2a784d1095a12bc174801f24de021c39c808b03ce0382043d2c101c1016e042849f090a15b2002c1250326006438c8161000a127c042840b01b2009c9948038804f009c0ac401982ae00641a084428033055c04e8442800b0214089815700b6439c043800524ea033c078809d08e24f7c0888018810f021424f812521ce0654021824b00ce0bac0f184cd01b211ec0bf4085824a044c0dc84dd00be073c29f86af0d6203c40428037032a019c043806d0c6618ac12585af01321ce40f28162810f021409281cf24ea0402042c125039e066c0c983430c66039a040c051038e0fb203dc2bb00df038c43182a31c5a3c647988f3f09263bea035c36b00dd01a609f813a8087066c0218e0e80cb2eb4042405f8226046433c4035a6c645e41a0803480b319ac3378a6080ab4a4443b93c9000d014e9b8839b07c20dbc029828d2536175c1e1809d069605d400b86331de64a44229844d0b6221dc0958183000e14fc35c81b90316024c265405387360f841e1809d02ea4dc41a080af253218cc779835f089a04ac0ae816d01261b3a00bc0e100a60e6c1e280c104c24b3400b8055252e4d9a02ac261078a323494b88e0802f4b0406083c500a609849668601002e034c186919d22060ce4608869d02f64422029c39b01c244941308bad050e22d443d8d17049216e443c86010c72040c33b4051838e2c7a01fc813022e00fc0d4800d0016457435385a5081a13440d1403f82ce1d0a01cc03f0071011e25581d480830144020804680a301048274047a0b61a1c82b40418082011c341905e808f4154020c6850d12414201fc03f086a011a01fce610866399201ec17f01e100ee0ce837110be43fc1a2820f064500e68218e63086e40d2015c0b92052410c35d8e648033014c015810d00320ec40e6909e806b439c938402f83861462015c053021a19ac00c40258006105c08b80bf01ea03c400887190956225c0e0817902c2009a010c71b056900560488455004a00541e28003082e0724017894b219100560a5808f0006105c0aa854d14ee008464681328023000c20b811700460054002801b030600ec01c81890056091c1db813701ba0bac0d880e103e607bc01a801103b500ee1a280c48073000c20b8181002a040201ac065100612f4087402f910e06fa015c0150006105c0804027822e1dd427e81a6802b006c2fd80bf0366045c02184130b4a19fc97593910556008c0018417030606dc89491070c6a22642aa818905d6009c00a8433208a0e4200acf5720a6407415e81c48007045c001808d010e024400a81e3006a02fc015802f115e0ef40d984132252169421481b50a4a295c0e18abc806b00540018091011a1044207809b013d00ae08b8003011a021c00a809103c600bc15585fb2722104c07785a5085202fc0d982e308f61fbc01a80e101e216a49758023005646ec14f855504a100d600f89411bd200aa017c1410956127c23d8184805740ec81b90390d06006200ac015000600bc015801b0122023408b8345013a065438c877509f605840d3849e8057024404391ef011a045c0c780350a7212cc078801f0036040c8a982510056038443182a31e6a3cc421c8f24806b062404881170e4900be00a800301220402015c09d0206099c9609103047a2e1a00ac003002e02443158605204a000c04880170c5618140b481790b6206040c48245049a092c11281170036060c3599019003605ac00a8b0b03862a3a00dc0ef088500561fd801502ca12e425f8fd91ece1d940c481e0800b065c05f849e8007001400140159ed612ec8484005802a00c403393eb00d602240348023000a18cc059900f1f3606f483682f315b5001630a80b3000a006c21c8f9303d2402200dcf99201a07840de822f15450016831843920d5000e00a80250062138c0b28003011e00f4020803f0046006c017802b000a3f1c14a8fca805f3d747ad8f5f0efe10e47b040058262138c0158615000a49140178ec1200206ac1158a50805f0a5476280e921e63c52015c02b20c61dfc833402b8c6604c483a84bb1d8e2a3a00dc031000600fc0ca803d0262023c0118041002a00940b2801b248a140c3bf802f006a00ec01c802b00a2089c5228a4b05ea12ec8514051a02a12ec547402b805606ac25d8ed2807704c401a803902624224235900b05ea29b201cc23511ae0f440e98464806b00e411a803b08723d9401a8f4a80773db47a6803585ea00d201ccf711e9e0bd411380359546070c522402f826200e40178f451e92) (ReplayFast.packedGroup 6 0x181c03f801480070004006819b0a7214fc0788719030611c40db861500060e6c14180248007004400680010012032c0cd85390a7e03c438c818308e206dc30a80230bba268c00180258da6005a011c663049e0174191851c8023003429f8183000200240658199033603cc29c80f10e3211c40db86150022005c009821325a216a425a8663009e1472006c001002205ec00683c30676066400481510506027442f807f06d60e6c303806101ea032c06e80d90a9e004c8af80ab0711004e07080e30009003600886150002004c38c8105001a0d140cd86f1002a005e000800902f6005c1ae859100e200761cb8d7b0085005e73680ed01d63afc7868045236d00560008345001200440bd80bf01ea018403686070362016a006c63301ea004400980dd0022004c31980170c5a16bc00e90ff0b624b4408280d90c6600d403580bb0046153c1968467002a003414d8030803b00041b8837307ae066c0cc80f302c6037406c80f5234d005e0088013020a00d431985a50b4e176c2ee85d700d6037406c80f5003a135c000800921fe005c011854f065a119c05482a103ae0052011c8b70075005e0fc8579044245a401b401382f602741a2863301ea005c2ec85dd0bae00741f0801306ce24b499c401d800e000400483c518f24ce407080cb0062076200bc09d068a18cc07a800100120d0431692d100260f1402980e1020e032c997814d03ae0762009c09d068a18cc07a800100120d040ad83e100c60e6c065932f03b242dc46a4011800200443698da902064cf491d40118c06000419d82830336066404e839b0622040c001834f0c5900160178312800742ec01640018006000431980230006000431983450302075403086070966011c24f80110106093c05b819a8003000c0cf800102260014255844d08a602ec052869502ed000600b800308b20094009833b068203d40cf811701ae061c0a3839d035a03941eb8000802f000c22c801306820d1401280f500aa1ebc0cf80330652005400b91b706460072019c00308b2004c1a08345067600cc012829b01ea00c40688017236e42dc0a28e128067181c8be822122d2064a012c00300260d141a087af067611640cf800b004a4cbc5d68015006245f4308403183ae0a9407f813525310096005800d0006004c1a2834101ca0da406d834500060d043d78459033e00f403b4015865201da009c00308b203d40cf819b089a004c03180150c06181c0bd812b0e32009408d8045009600c495b8056804b000c22680150c0604ac38c817b0c0e067c07a801300c6116401292c30062017419140319c9a01f2012c003002a180c0bd860708b2066c0cc814f01ca440c00b807b02650056001801308b2066c0cc814f02aa18b40fc85a9002a0094072839b2206005c0998a7905761b4403740258006004c31685dd08b206640aa81f901ea00940c381ad0e32017403e4025802a000c009862d0bba11640cc815503f2067c07a8063006a066c0a7813300ae479c1ef8e4d0e3201f200ac003002618b42ee8459033205540fc819f01ea018c01a819b0242046c022801500ae3934194801d816a3b5200ac063256d004e00184590332053c0aa8153033603d40cf80130cc6039400e9103026649544354013800611640cc814f033603d40cf801301ca0e6c00e81f72699004e00180f508b2066c0cc819f002614e42a284b1036e250c00a8147004a2eb402b83ee804b06dc03581170eea15ac0dd92c101c500560658045019206bc0dd8a6701c5004e00184590332053c0cd80f500d6045c00980cb008a46040ab931c8027067c001844d014a189c22c819b0332053c0aa80f500d6045c0a380150da2004c2db8467001a04cc011d2c100b10056081809c8027051c02b8db50a9e037404e4003833e004c0018011002600540d6871901ca00940a392bd02d60624013818702ae024453b861109be01f200ac013033e00c4011809502aa0052018c19f0026009c04e81030e3200940ef40038006105c08b8113000a12ac8a881c103122222013c3450061004e0cf8085068200cc032801320a6399433291cd127a03ac0bc88c11e09004e0cf8085068200cc0328027068a004c73584d50cca47340b58179088e1202009c19f010a0d040198065004e22e41a2806b002603b42408447010e199403b80491d79021e08b81130956050407c83d907ae037a032c6a3004e22e4042833b06820d1401992b9033e01941ec83d701161de419481c32386029c16f80d701ca36b404383f52551022e035811702e60454269818b26a221b2032c1ad028200f2019c0270066021419d80870116064c0cf80a3068a0d04094935f00ca01da043c19f010d022e04280a30676009c1a28341006604a40cf87790386029c043c0d7073a03946d680130cc60632019c0850682067c271818b02d6073c3328165006600f47ac9049052a40ba01ec779055e070c1a840338056414c814904307423992013c0f5005601ac0438193004e054c05f811701ea06cc23d8033007a13ec01c4027822e073c2058026810f021405f81b7022e0cec1a0806b033e062c04391f50c6a473c0bb812f090e233a043c085017e065c1ec811701ea0d04035802b017e01340d9847b029215aa042c067010e02140cc8155033603cc035819f022e199404580d7030e051c1ce80e50236)) (q (ReplayFast.packedGroup 5 0x71c505400d87a2072a005c0010239001e0ab8001001d00160048111022e002c00383c3000a00448de400b801200140058111237a02041ce83c3001900461ce800d81b20f82005c117001211cc0024009800600240e389248013072c5734007800e01a40024007800205743698f8a800b00040a14003803600060008003004e027437881030e32217c002800701ea058493a800900160f1464683db06ce487c006806100da181c5c3400d817e0404689847b2566153c12882130da6024c07d84f28017000c013809d0206038c15180e100bd00260018027013a040c00080090736440c14180e300b5001e0018027002d001600280010006009c04e86f102060414004939f01960e6c88182830da613cc049913f0ff230c46178c2b182614cc5d7400580060014047849e800b127c00380030002009c04e81050012001433180571d750016001809101120004013809d0de2040c082871900120e6c881828304361b4c0024007800602440138001001242dc1cd910307b6016406340059d7e3acc757835d0b2200a4038822f0039000e0008003002a004c003818300ce00140818187024e05ec0db8175013a445c6d480bf1a26032c1a2812d00164a7c8e181d8800b0054000800d01ea002424380110f56109492780048023003407a8003007100360008013000e060c0048010800f004c00a800102221b4c00b8341068a4ae400c8009003e03d40068193000e00849818791127a0f140ad40218002000c0048015002e0d041a292b923860b5200fc00300720066009800102221b4c2a18541002a000c06c8447007e10949278485054601041ae905c802f036404e40138676027406c80150676066c53b90bb009a06640798133099e054400f828307360274081836b10be0f0c0d384d30196457c0558012802b000c0518001228222ec00a8103020a002400b83c50766109413090ff04d203d406586630eba02c42d281d903fa470a00bc0150206000400180a32282038c0b282a320a239a47fc87ad205900560008003014602741a2833b248a005407a8017111600641e280e301c20a8c82e80290cea1e1200cc001013a0cec00b888b0012056c1f0836707360d84065866301c601041ae8c9311e63afa00bc3c7026a06441b383b2802b000c015400782f6001c008c39103be0d640d081c315162a7454d80d508be0082006c17b00060004004817d000e11c4006818b01e6058c0398e3f05a90036118889d05aa006411b82b88007000400685390a7e03c438c818308e206dc30a8003068a0cec4458633006a03d422980f7002212d400b84dc802316a48d64003800603d403081690c66) (ReplayFast.packedGroup 2 0x7000a002400080032616071c0e8800b15362a7438d8a948007061c00140058186001c38c80048017061c03a4005800a03c2003c0070007000c8df4007801a001c8e480070022003c03c800b038e2c72008c007001e002c0c38147015a071c0288b030cd60f8c57c90b9157a19341ad400f95ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25830 : (runProg 6 (evenMask 217) (s25830,get4 s25830 0) p25830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h72 h79 h80 h88 h103 h104 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7578,(R u1 Z3 1)⟩,⟨Z933,Z4986,Z933,Z933⟩,⟨Z1735,(R (R Z5651 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R Z6640 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z159 8),Z4096,(R Z7751 u108 108),(R u8 Z159 8)⟩,⟨Z1127,Z5158,Z1127,Z1127⟩,⟨Z1960,(R (R (R Z5783 u60 60) u120 120) u124 124),Z1960,Z1960⟩,⟨(R Z2839 u103 103),Z6845,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1391,(R (R (R Z5288 u79 79) u103 103) u120 120),Z1391,Z1391⟩,⟨Z2233,Z6014,Z2233,Z2233⟩,⟨Z3209,(R (R Z7109 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1499 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,(R (R Z7332 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R (R Z7640 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z986,(R (R Z5044 u60 60) u124 124),Z986,Z986⟩,⟨Z1799,(R (R Z5695 u60 60) u124 124),Z1799,Z1799⟩,⟨(R Z2652 u60 60),Z6737,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4151,(R Z7820 u108 108),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R Z5194 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R Z5827 u103 103),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨Z2942,Z6897,Z2942,Z2942⟩⟩,⟨⟨Z499,(R Z4440 u103 103),Z499,Z499⟩,⟨Z1414,(R Z5312 u79 79),Z1414,Z1414⟩,⟨Z2264,Z6146,Z2264,Z2264⟩,⟨Z3272,Z7131,Z3272,Z3272⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4694 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2496 49),(R (R Z6450 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3566,(R Z7379 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R (R Z7659 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1023,Z5073,Z1023,Z1023⟩,⟨Z1834,(R Z5725 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,(R Z4194 u79 79),Z292,Z292⟩,⟨Z1323,(R Z5224 u79 79),Z1323,Z1323⟩,⟨Z2157,(R (R Z5854 u60 60) u124 124),Z2157,Z2157⟩,⟨Z3018,Z6982,Z3018,Z3018⟩⟩,⟨⟨Z525,(R Z4539 u120 120),Z525,Z525⟩,⟨Z1451,(R Z5369 u120 120),Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3319,Z7169,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4726 u60 60) u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1569 29),(R Z5560 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,(R (R Z7509 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R (R Z7686 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z5114,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5746,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2783 u120 120),(R (R Z6820 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4239 u79 79) u120 120),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1352,(R Z5259 u79 79),Z1352,Z1352⟩,⟨(R Z2188 u108 108),(R (R Z5907 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7059,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z563 u79 79),Z4584,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1483 29),(R (R (R Z5412 u60 60) u120 120) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z6278,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3395,Z7242,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4936 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5588,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3684,(R Z7546 u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7588,(R u1 Z18 1)⟩,⟨Z957,Z5007,Z957,Z957⟩,⟨Z1755,(R (R Z5669 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z6668,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z4115,Z7757,Z176⟩,⟨(R Z1143 u88 88),(R (R Z5168 u103 103) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1965 104),(R (R Z5799 u60 60) u124 124),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2851,Z6854,Z2851,Z2851⟩⟩,⟨⟨Z478,(R Z4338 u103 103),Z478,Z478⟩,⟨Z1396,(R Z5292 u79 79),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6028,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3237,(R (R Z7114 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z593,(R Z4647 u103 103),Z593,Z593⟩,⟨(R u29 Z1503 29),Z5474,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6414,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3503,(R (R Z7340 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R (R Z7646 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z992,(R Z5052 u120 120),Z992,Z992⟩,⟨(R Z1814 u103 103),Z5701,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2670,Z6742,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),(R Z4160 u103 103),Z7843,(R u65 Z239 65)⟩,⟨(R Z1199 u88 88),(R (R Z5200 u79 79) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z6949,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z504,Z4492,Z504,Z504⟩,⟨Z1421,Z5329,Z1421,Z1421⟩,⟨(R Z2268 u60 60),Z6155,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3279,(R Z7138 u108 108),Z3279,Z3279⟩⟩,⟨⟨Z671,(R (R Z4700 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1535 93),(R Z5524 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,Z7491,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u65 Z68 65)⟩,⟨Z1030,Z5079,Z1030,Z1030⟩,⟨Z1847,(R Z5730 u103 103),Z1847,Z1847⟩,⟨Z2742,(R Z6799 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R Z296 u72 72),(R Z4210 u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1330,(R (R Z5231 u79 79) u120 120),Z1330,Z1330⟩,⟨Z2161,(R (R Z5861 u60 60) u124 124),Z2161,Z2161⟩,⟨Z3043,Z6992,Z3043,Z3043⟩⟩,⟨⟨Z536,Z4546,Z536,Z536⟩,⟨(R Z1462 u124 124),(R (R Z5379 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),Z6242,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3326,Z7209,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z783 16),Z4732,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1590 93),(R Z5565 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3649,Z7513,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4056 u79 79),Z7694,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z5131,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R (R Z5750 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2792,(R (R Z6825 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R (R Z4244 u60 60) u79 79) u124 124),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1356,(R Z5266 u79 79),Z1356,Z1356⟩,⟨Z2197,Z5980,Z2197,Z2197⟩,⟨Z3158,Z7085,Z3158,Z3158⟩⟩,⟨⟨Z567,Z4595,Z567,Z567⟩,⟨(R u93 Z1487 93),Z5424,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z6350,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,Z7259,Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4949 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5607,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6574 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3708,Z7558,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7601,(R u65 Z22 65)⟩,⟨Z962,(R (R Z5026 u60 60) u124 124),Z962,Z962⟩,⟨Z1761,Z5675,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z6712,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z187,(R Z4124 u79 79),(R Z7779 u108 108),Z187⟩,⟨Z1148,(R (R Z5180 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨Z2893,(R Z6867 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z486,(R (R Z4359 u60 60) u124 124),Z486,Z486⟩,⟨Z1406,(R (R (R Z5304 u60 60) u79 79) u124 124),Z1406,Z1406⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨Z3258,Z7118,Z3258,Z3258⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4663 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6426,Z2435,Z2435⟩,⟨Z3530,Z7347,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3843,(R (R Z7650 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z999,(R Z5057 u79 79),Z999,Z999⟩,⟨Z1820,(R (R Z5706 u60 60) u124 124),Z1820,Z1820⟩,⟨(R Z2678 u124 124),(R (R Z6752 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4176 u120 120),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1281 93),(R Z5207 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R Z5837 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z6962,Z2992,Z2992⟩⟩,⟨⟨Z509,Z4511,Z509,Z509⟩,⟨(R Z1437 u60 60),Z5345,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2301 45),Z6178,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3294,(R Z7154 u108 108),Z3294,Z3294⟩⟩,⟨⟨Z715,(R (R (R Z4712 u60 60) u120 120) u124 124),Z715,Z715⟩,⟨(R u29 Z1555 29),(R Z5534 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3614,Z7496,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R (R Z7674 u24 24) u88 88),Z88⟩,⟨(R Z1037 u88 88),(R (R Z5085 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1854,(R Z5734 u120 120),Z1854,Z1854⟩,⟨Z2754,Z6807,Z2754,Z2754⟩⟩,⟨⟨Z300,(R Z4215 u79 79),Z300,Z300⟩,⟨Z1336,(R Z5242 u79 79),Z1336,Z1336⟩,⟨Z2179,(R (R Z5866 u60 60) u124 124),Z2179,Z2179⟩,⟨(R Z3047 u124 124),Z7003,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z546,Z4555,Z546,Z546⟩,⟨(R u29 Z1468 29),(R (R Z5387 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6252,Z2329,Z2329⟩,⟨Z3337,(R (R Z7228 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4918 u60 60) u124 124),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3671,Z7522,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,Z7701,(R u65 Z127 65)⟩,⟨Z1101,(R Z5140 u103 103),Z1101,Z1101⟩,⟨(R Z1945 u40 40),(R (R Z5764 u103 103) u120 120),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2807,Z6829,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z408 1),(R Z4251 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R Z5275 u79 79),Z1360,Z1360⟩,⟨Z2209,Z5990,Z2209,Z2209⟩,⟨Z3182,(R (R Z7095 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z574,(R (R Z4611 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1491 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,Z7281,Z3460,Z3460⟩⟩,⟨⟨Z907,Z4964,Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5625 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z6584,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3718,(R (R Z7569 u24 24) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R (R Z7634 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z979,(R Z5035 u103 103),Z979,Z979⟩,⟨Z1770,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1770,Z1770⟩,⟨Z2647,Z6732,Z2647,Z2647⟩⟩,⟨⟨Z191,Z4143,Z7784,Z191⟩,⟨(R Z1172 u24 24),(R Z5189 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2001 u40 40),Z5816,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2928 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4402,Z495,Z495⟩,⟨Z1410,(R (R Z5308 u79 79) u120 120),Z1410,Z1410⟩,⟨Z2255,(R (R Z6124 u24 24) u88 88),Z2255,Z2255⟩,⟨Z3264,Z7124,Z3264,Z3264⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4683 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6436,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3540,(R Z7363 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R (R Z7655 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z5069 u79 79) u120 120),Z1009,Z1009⟩,⟨Z1827,(R Z5721 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R Z6772 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,Z4183,Z281,Z281⟩,⟨Z1304,(R Z5217 u79 79),Z1304,Z1304⟩,⟨Z2150,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2150,Z2150⟩,⟨(R Z2996 u124 124),(R (R Z6976 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z513,(R Z4524 u103 103),Z513,Z513⟩,⟨Z1444,(R Z5359 u120 120),Z1444,Z1444⟩,⟨(R u109 Z2314 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7163,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4719 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5543 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R (R (R Z7505 u24 24) u88 88) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R (R Z7679 u24 24) u88 88),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),(R Z5107 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1863 104),(R (R Z5740 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2777,Z6813,Z2777,Z2777⟩⟩,⟨⟨Z320,(R (R Z4224 u79 79) u103 103),Z320,Z320⟩,⟨Z1347,(R Z5253 u79 79),Z1347,Z1347⟩,⟨(R Z2184 u108 108),(R (R (R Z5870 u60 60) u120 120) u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3051,Z7033,Z3051,Z3051⟩⟩,⟨⟨(R Z559 u79 79),Z4568,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z5400 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R Z6266 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3352,(R (R Z7235 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4932 u79 79),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1645,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2550 113),(R Z6542 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3677,(R Z7532 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z139,Z4082,Z7723,Z139⟩,⟨(R Z1117 u24 24),(R Z5149 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1950 u40 40),Z5768,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2835 u120 120),Z6834,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4274,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1380,Z1380⟩,⟨Z2229,(R Z6004 u108 108),Z2229,Z2229⟩,⟨Z3199,(R Z7100 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z578 16),Z4620,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1495 93),Z5452,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R Z6374 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R Z7313 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z927,(R Z4975 u120 120),Z927,Z927⟩,⟨Z1723,(R (R Z5644 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6596,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3729,(R (R Z7574 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,Z7579,(R u1 Z5 1)⟩,⟨Z934,(R (R Z4988 u60 60) u124 124),Z934,Z934⟩,⟨Z1736,(R (R Z5660 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2603 113),(R Z6648 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z160 8),(R (R Z4110 u60 60) u124 124),(R Z7752 u108 108),(R u8 Z160 8)⟩,⟨Z1131,(R Z5161 u120 120),Z1131,Z1131⟩,⟨(R u104 Z1961 104),(R Z5785 u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2841,(R Z6849 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z471,Z4330,Z471,Z471⟩,⟨Z1393,(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),Z1393,Z1393⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨Z3211,(R (R (R Z7111 u24 24) u88 88) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z583 16),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨(R u45 Z2396 45),Z6408,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3496,(R (R Z7333 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R (R Z7641 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z988,(R (R Z5048 u60 60) u124 124),Z988,Z988⟩,⟨Z1800,Z5697,Z1800,Z1800⟩,⟨(R Z2653 u60 60),Z6738,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4155,(R Z7821 u108 108),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R Z5196 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R (R Z5829 u60 60) u103 103) u124 124),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨Z2946,(R (R Z6920 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z500,(R (R Z4458 u60 60) u124 124),Z500,Z500⟩,⟨Z1415,Z5318,Z1415,Z1415⟩,⟨(R Z2265 u60 60),Z6152,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3273,Z7132,Z3273,Z3273⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4696 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5516,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R (R Z6452 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7386,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u65 Z65 65)⟩,⟨Z1024,Z5075,Z1024,Z1024⟩,⟨Z1838,(R Z5727 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2726 113),Z6795,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z293,(R Z4198 u79 79),Z293,Z293⟩,⟨Z1327,(R (R Z5227 u79 79) u103 103),Z1327,Z1327⟩,⟨Z2158,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2158,Z2158⟩,⟨(R Z3023 u60 60),Z6983,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,(R (R Z4542 u60 60) u124 124),Z531,Z531⟩,⟨Z1453,(R (R Z5370 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3320,(R (R Z7203 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4727 u60 60) u124 124),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1580 93),(R Z5561 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z6488 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3642,(R (R Z7510 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,Z7688,(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z5122,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u120 120),(R (R (R Z6822 u24 24) u88 88) u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4240 u79 79) u120 120),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1353,(R (R Z5260 u79 79) u103 103),Z1353,Z1353⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7066,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z564 u79 79),Z4587,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),(R Z5413 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,Z7251,Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4939,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5593,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3686,(R Z7550 u108 108),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7591,(R u65 Z19 65)⟩,⟨Z958,(R (R Z5009 u60 60) u124 124),Z958,Z958⟩,⟨Z1756,Z5670,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6676,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z177,Z4118,(R Z7776 u108 108),Z177⟩,⟨(R Z1144 u88 88),(R (R (R Z5169 u60 60) u103 103) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1966 104),(R (R Z5804 u60 60) u124 124),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2864 u24 24) u40 40),(R Z6863 u108 108),(R (R Z2864 u24 24) u40 40),(R (R Z2864 u24 24) u40 40)⟩⟩,⟨⟨Z482,(R Z4354 u120 120),Z482,Z482⟩,⟨Z1401,(R (R (R Z5295 u60 60) u79 79) u124 124),Z1401,Z1401⟩,⟨(R Z2239 u108 108),(R (R Z6054 u24 24) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3242,(R (R Z7115 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z594,(R Z4648 u103 103),Z594,Z594⟩,⟨(R u29 Z1504 29),Z5475,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2411 109),Z6416,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3505,(R (R Z7341 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R (R Z7647 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z993,(R Z5053 u120 120),Z993,Z993⟩,⟨Z1815,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1815,Z1815⟩,⟨(R (R Z2675 u120 120) u124 124),Z6743,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z244,Z4164,Z7845,Z244⟩,⟨Z1200,(R Z5203 u79 79),Z1200,Z1200⟩,⟨(R u109 Z2110 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,(R Z6952 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z506,(R (R Z4502 u60 60) u124 124),Z506,Z506⟩,⟨Z1424,Z5335,Z1424,Z1424⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3280,Z7139,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z682 16),Z4706,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1536 93),Z5526,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2509 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R (R (R Z7671 u24 24) u88 88) u108 108),(R u65 Z69 65)⟩,⟨Z1031,Z5081,Z1031,Z1031⟩,⟨Z1848,(R Z5731 u103 103),Z1848,Z1848⟩,⟨Z2748,Z6800,Z2748,Z2748⟩⟩,⟨⟨(R Z297 u72 72),(R Z4211 u79 79),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1332,(R (R (R Z5232 u60 60) u79 79) u124 124),Z1332,Z1332⟩,⟨Z2162,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2162,Z2162⟩,⟨Z3044,(R Z6994 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z537,Z4547,Z537,Z537⟩,⟨(R Z1463 u124 124),Z5380,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2325 109),Z6244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,Z7217,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4904 u79 79),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1592 93),Z5567,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6508 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3651,(R Z7515 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R Z7698 u108 108),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z5133,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1930,(R (R Z5751 u60 60) u124 124),Z1930,Z1930⟩,⟨Z2795,(R (R Z6826 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4247 u79 79),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1357,(R Z5267 u79 79),Z1357,Z1357⟩,⟨Z2198,(R (R Z5982 u24 24) u88 88),Z2198,Z2198⟩,⟨Z3179,Z7086,Z3179,Z3179⟩⟩,⟨⟨Z569,Z4599,Z569,Z569⟩,⟨(R u93 Z1488 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),(R (R Z6353 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3430,Z7262,Z3430,Z3430⟩⟩,⟨⟨Z883,Z4961,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5621 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z6576 u108 108),Z2574,Z2574⟩,⟨Z3710,Z7565,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7602,(R u65 Z23 65)⟩,⟨Z967,(R Z5031 u103 103),Z967,Z967⟩,⟨Z1762,(R (R Z5677 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4126,(R Z7780 u108 108),(R Z188 u72 72)⟩,⟨Z1167,(R (R Z5184 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1996,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1996,Z1996⟩,⟨(R u49 Z2895 49),Z6871,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4362,Z488,Z488⟩,⟨Z1407,(R Z5305 u79 79),Z1407,Z1407⟩,⟨Z2244,Z6114,Z2244,Z2244⟩,⟨Z3260,Z7119,Z3260,Z3260⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4664 u60 60) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u40 40),Z6428,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3531,Z7353,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R (R Z7651 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1003,(R Z5062 u79 79),Z1003,Z1003⟩,⟨Z1821,(R (R Z5714 u60 60) u124 124),Z1821,Z1821⟩,⟨(R (R Z2679 u120 120) u124 124),Z6766,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4178 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1286 93),(R Z5213 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),(R (R Z6971 u24 24) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z510,Z4519,Z510,Z510⟩,⟨(R Z1439 u60 60),Z5347,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2303 45),Z6182,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3300,(R Z7156 u108 108),Z3300,Z3300⟩⟩,⟨⟨(R Z718 u80 80),(R Z4714 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3615,(R (R Z7501 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R (R Z7675 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),Z5093,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1856 104),(R (R Z5735 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2757,Z6808,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z308 8),(R Z4219 u79 79),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1341,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1341,Z1341⟩,⟨Z2180,(R (R Z5867 u60 60) u124 124),Z2180,Z2180⟩,⟨(R Z3048 u124 124),(R Z7016 u108 108),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z547,Z4556,Z547,Z547⟩,⟨(R u29 Z1470 29),Z5388,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R (R Z7229 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4923 u79 79),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u16 Z1625 16),(R (R Z5578 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2531 49),Z6528,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3672,(R Z7524 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,Z7702,(R u65 Z128 65)⟩,⟨Z1102,(R Z5144 u120 120),Z1102,Z1102⟩,⟨(R Z1946 u40 40),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2828,Z6830,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),(R Z4252 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R Z5279 u79 79),Z1368,Z1368⟩,⟨Z2210,Z5992,Z2210,Z2210⟩,⟨Z3183,Z7096,Z3183,Z3183⟩⟩,⟨⟨Z575,Z4614,Z575,Z575⟩,⟨(R u93 Z1492 93),Z5441,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),Z6362,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,Z7292,Z3462,Z3462⟩⟩,⟨⟨Z908,Z4965,Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z6586,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3721,(R (R (R Z7571 u24 24) u88 88) u108 108),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R (R (R Z7636 u24 24) u88 88) u108 108),(R u65 Z27 65)⟩,⟨Z983,Z5036,Z983,Z983⟩,⟨Z1788,(R Z5685 u103 103),Z1788,Z1788⟩,⟨(R Z2649 u60 60),Z6734,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z192 u72 72),Z4147,Z7785,(R Z192 u72 72)⟩,⟨(R Z1173 u24 24),(R (R Z5190 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2002 u40 40),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2933 113),Z6891,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z496,(R (R Z4410 u60 60) u124 124),Z496,Z496⟩,⟨Z1411,(R (R Z5309 u79 79) u120 120),Z1411,Z1411⟩,⟨Z2257,Z6130,Z2257,Z2257⟩,⟨Z3266,Z7126,Z3266,Z3266⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4684 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5501,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z6442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3542,Z7364,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,(R (R Z7656 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1017,(R (R (R Z5070 u60 60) u79 79) u124 124),Z1017,Z1017⟩,⟨Z1828,(R (R Z5722 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z6775,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z4184,Z282,Z282⟩,⟨Z1307,(R (R Z5218 u79 79) u120 120),Z1307,Z1307⟩,⟨Z2151,(R Z5848 u120 120),Z2151,Z2151⟩,⟨Z2997,(R (R Z6977 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z518,Z4527,Z518,Z518⟩,⟨Z1445,(R (R Z5360 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2316 109),Z6192,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3313 u124 124),Z7164,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z722,(R (R Z4722 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1566 29),(R Z5547 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,(R (R Z7506 u24 24) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R (R Z7681 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z1042,Z5108,Z1042,Z1042⟩,⟨(R Z1868 u108 108),(R Z5743 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2780,Z6815,Z2780,Z2780⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4231 u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1348,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1348,Z1348⟩,⟨(R Z2185 u108 108),(R Z5871 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3105,Z7055,Z3105,Z3105⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4579 u60 60) u124 124),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1474 29),(R (R Z5405 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),(R Z6268 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3355,Z7238,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4933 u79 79) u120 120),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5584 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R Z6544 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3679,Z7533,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,Z4087,(R Z7734 u108 108),Z141⟩,⟨(R Z1118 u24 24),(R (R Z5154 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 Z1951 104),(R (R Z5771 u60 60) u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6839,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4276,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R Z5283 u79 79),Z1383,Z1383⟩,⟨Z2230,Z6006,Z2230,Z2230⟩,⟨Z3205,Z7103,Z3205,Z3205⟩⟩,⟨⟨Z579,(R Z4623 u103 103),Z579,Z579⟩,⟨(R u93 Z1496 93),Z5455,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z6378,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3488,Z7318,Z3488,Z3488⟩⟩,⟨⟨Z930,(R (R Z4976 u60 60) u124 124),Z930,Z930⟩,⟨Z1727,(R (R (R Z5647 u60 60) u120 120) u124 124),Z1727,Z1727⟩,⟨(R u49 Z2589 49),(R Z6630 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3730,(R (R Z7575 u24 24) u88 88),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3738,Z7582,(R u1 Z9 1)⟩,⟨Z936,(R Z4998 u120 120),Z936,Z936⟩,⟨Z1737,(R Z5664 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2604 113),(R Z6652 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z165,(R (R Z4111 u60 60) u124 124),(R Z7753 u108 108),Z165⟩,⟨Z1140,(R (R Z5162 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u104 Z1962 104),(R (R Z5786 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2842,Z6850,Z2842,Z2842⟩⟩,⟨⟨Z472,Z4334,Z472,Z472⟩,⟨Z1394,(R (R Z5290 u79 79) u103 103),Z1394,Z1394⟩,⟨(R Z2236 u108 108),Z6020,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3234,(R (R Z7112 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z584 16),(R Z4643 u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1501 29),Z5463,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),Z6410,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3498,(R (R Z7334 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R (R Z7643 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z989,Z5050,Z989,Z989⟩,⟨(R Z1812 u103 103),(R (R Z5699 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2654 u60 60),Z6739,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z4156,(R Z7823 u108 108),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R Z5197 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5830 u103 103),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨Z2965,Z6923,Z2965,Z2965⟩⟩,⟨⟨Z501,(R (R Z4459 u60 60) u124 124),Z501,Z501⟩,⟨Z1416,(R Z5323 u120 120),Z1416,Z1416⟩,⟨(R Z2266 u60 60),Z6153,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3274,Z7133,Z3274,Z3274⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4698 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3581,(R (R Z7489 u24 24) u88 88),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u65 Z66 65)⟩,⟨Z1025,Z5076,Z1025,Z1025⟩,⟨(R Z1840 u40 40),(R (R Z5728 u103 103) u120 120),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2731,Z6796,Z2731,Z2731⟩⟩,⟨⟨(R Z294 u72 72),(R Z4203 u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1328,(R Z5229 u79 79),Z1328,Z1328⟩,⟨Z2159,(R Z5859 u120 120),Z2159,Z2159⟩,⟨Z3038,(R Z6985 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z534,(R (R Z4543 u60 60) u124 124),Z534,Z534⟩,⟨Z1456,Z5372,Z1456,Z1456⟩,⟨(R u109 Z2322 109),Z6224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,Z7205,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4728 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R (R Z6492 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3644,(R (R Z7511 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4054 u79 79),(R Z7690 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R Z5748 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2786 u120 120),(R (R Z6823 u24 24) u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4242 u60 60) u79 79) u124 124),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1354,(R (R Z5264 u79 79) u120 120),Z1354,Z1354⟩,⟨Z2191,Z5964,Z2191,Z2191⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7083 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z565,(R Z4591 u103 103),Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6286,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,Z7255,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4945,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5595 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3688,Z7555,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7598 u108 108),(R u65 Z20 65)⟩,⟨Z959,(R (R Z5018 u60 60) u124 124),Z959,Z959⟩,⟨Z1759,Z5671,Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6680,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,Z4119,(R Z7777 u108 108),Z181⟩,⟨(R Z1145 u88 88),(R Z5171 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,(R Z5807 u120 120),Z1968,Z1968⟩,⟨(R (R Z2865 u24 24) u40 40),(R Z6865 u108 108),(R (R Z2865 u24 24) u40 40),(R (R Z2865 u24 24) u40 40)⟩⟩,⟨⟨Z483,(R Z4356 u120 120),Z483,Z483⟩,⟨Z1402,(R (R (R Z5300 u60 60) u79 79) u124 124),Z1402,Z1402⟩,⟨(R Z2240 u108 108),(R (R Z6056 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3245,(R (R Z7116 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨(R u29 Z1505 29),Z5476,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z6422 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3506,Z7344,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R (R Z7648 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z997,(R (R Z5054 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1817 u103 103),(R Z5703 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6744,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z247,Z4167,Z7847,Z247⟩,⟨Z1254,(R (R Z5204 u79 79) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2989,Z6953,Z2989,Z2989⟩⟩,⟨⟨Z507,(R (R Z4503 u60 60) u124 124),Z507,Z507⟩,⟨Z1425,(R (R Z5337 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2298 45),Z6162,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3284,Z7142,Z3284,Z3284⟩⟩,⟨⟨Z696,(R (R (R Z4710 u60 60) u120 120) u124 124),Z696,Z696⟩,⟨Z1553,Z5527,Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R (R (R Z6466 u24 24) u88 88) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3596,(R Z7494 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R (R (R Z7672 u24 24) u88 88) u108 108),(R u65 Z70 65)⟩,⟨Z1035,Z5083,Z1035,Z1035⟩,⟨(R u104 Z1850 104),Z5732,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2749,Z6801,Z2749,Z2749⟩⟩,⟨⟨Z298,(R Z4212 u79 79),Z298,Z298⟩,⟨Z1333,(R Z5233 u79 79),Z1333,Z1333⟩,⟨Z2170,(R Z5864 u120 120),Z2170,Z2170⟩,⟨Z3045,Z6995,Z3045,Z3045⟩⟩,⟨⟨Z541,Z4548,Z541,Z541⟩,⟨(R Z1464 u124 124),Z5381,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z6246 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3331,(R Z7220 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4905,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1594 93),(R Z5573 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),Z6512,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3652,Z7516,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4071,Z7699,(R u65 Z125 65)⟩,⟨Z1091,(R (R Z5135 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1934,Z5752,Z1934,Z1934⟩,⟨Z2796,(R (R Z6827 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4248 u79 79),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1358,(R (R Z5269 u79 79) u103 103),Z1358,Z1358⟩,⟨Z2199,(R (R Z5984 u24 24) u88 88),Z2199,Z2199⟩,⟨Z3180,(R Z7088 u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z570 16),(R Z4606 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,(R Z7276 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z894,(R Z4962 u120 120),Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5622 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z6578,Z2575,Z2575⟩,⟨Z3712,(R (R Z7567 u24 24) u88 88),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R Z7612 u108 108),(R u65 Z24 65)⟩,⟨Z968,(R (R Z5032 u103 103) u120 120),Z968,Z968⟩,⟨Z1763,Z5678,Z1763,Z1763⟩,⟨Z2628,Z6726,Z2628,Z2628⟩⟩,⟨⟨(R Z189 u72 72),Z4128,Z7782,(R Z189 u72 72)⟩,⟨(R Z1169 u24 24),(R (R (R Z5187 u60 60) u120 120) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1998 u40 40),(R (R Z5814 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2921 113),Z6874,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4368,Z489,Z489⟩,⟨Z1408,(R Z5306 u79 79),Z1408,Z1408⟩,⟨Z2246,Z6118,Z2246,Z2246⟩,⟨Z3261,(R Z7121 u108 108),Z3261,Z3261⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4667,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 Z2469 104),Z6432,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3534,(R Z7355 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3852,(R (R (R Z7653 u24 24) u88 88) u108 108),(R u1 Z42 1)⟩,⟨Z1004,(R Z5064 u79 79),Z1004,Z1004⟩,⟨Z1822,Z5716,Z1822,Z1822⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6767 u24 24) u88 88),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4179 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1292 93),(R (R Z5214 u79 79) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,(R (R Z5844 u60 60) u124 124),Z2133,Z2133⟩,⟨(R Z2994 u124 124),(R (R Z6972 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z511,Z4520,Z511,Z511⟩,⟨Z1440,(R (R Z5349 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z6184,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3306,Z7159,Z3306,Z3306⟩⟩,⟨⟨(R Z719 u80 80),(R Z4715 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5540,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R (R Z7502 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R (R Z7677 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1039,(R Z5098 u120 120),Z1039,Z1039⟩,⟨(R u104 Z1857 104),Z5736,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2768,(R Z6811 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z309 8),(R Z4220 u79 79),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1343,(R Z5246 u79 79),Z1343,Z1343⟩,⟨Z2182,Z5868,Z2182,Z2182⟩,⟨(R Z3049 u124 124),Z7028,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z548,(R Z4560 u103 103),Z548,Z548⟩,⟨(R u29 Z1471 29),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z6258,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3341,(R (R (R Z7231 u24 24) u88 88) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4926 u79 79),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R Z1628 u24 24),Z5579,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2532 49),Z6534,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3674,Z7525,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R Z7712 u108 108),(R u65 Z129 65)⟩,⟨Z1114,(R (R Z5145 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1947 u40 40),(R Z5766 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2831,(R Z6832 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z5280 u79 79),Z1369,Z1369⟩,⟨Z2211,Z5994,Z2211,Z2211⟩,⟨Z3195,Z7097,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z576 16),Z4615,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),Z5442,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z6366,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3464,(R (R Z7308 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z920,(R Z4971 u103 103),Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5635 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3725,(R (R Z7572 u24 24) u88 88),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R (R Z7637 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z984,Z5037,Z984,Z984⟩,⟨Z1789,(R (R Z5690 u60 60) u124 124),Z1789,Z1789⟩,⟨(R Z2650 u60 60),Z6735,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z193 u72 72),Z4148,Z7787,(R Z193 u72 72)⟩,⟨Z1187,(R (R Z5191 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u104 Z2067 104),(R (R Z5824 u103 103) u120 120),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2934 113),(R Z6894 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,(R (R Z4411 u60 60) u124 124),Z497,Z497⟩,⟨Z1412,(R (R (R Z5310 u60 60) u79 79) u124 124),Z1412,Z1412⟩,⟨Z2260,Z6134,Z2260,Z2260⟩,⟨Z3267,Z7128,Z3267,Z3267⟩⟩,⟨⟨Z618,Z4687,Z618,Z618⟩,⟨(R u93 Z1529 93),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),Z6444,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3543,Z7367,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R (R Z7657 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1018,(R Z5071 u79 79),Z1018,Z1018⟩,⟨Z1832,Z5723,Z1832,Z1832⟩,⟨(R u113 Z2714 113),Z6777,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z4187,Z290,Z290⟩,⟨Z1321,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1321,Z1321⟩,⟨Z2152,(R (R Z5851 u60 60) u124 124),Z2152,Z2152⟩,⟨(R Z2998 u124 124),(R (R Z6979 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z519,Z4534,Z519,Z519⟩,⟨Z1447,Z5364,Z1447,Z1447⟩,⟨(R u109 Z2317 109),Z6196,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7166,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4723 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1567 29),Z5550,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3637,(R (R Z7507 u24 24) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R (R Z7683 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z5110,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R Z5744 u60 60) u124 124),Z1871,Z1871⟩,⟨(R Z2781 u120 120),(R (R Z6818 u24 24) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4234 u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1349,(R Z5256 u79 79),Z1349,Z1349⟩,⟨(R Z2186 u108 108),(R (R Z5872 u60 60) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7056 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4580 u60 60) u124 124),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1477 29),(R (R Z5409 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z6270,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3357,Z7239,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4934 u60 60) u79 79) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),(R (R Z5585 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),Z6546,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,Z7536,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4092 u103 103),Z7735,(R u8 Z154 8)⟩,⟨(R Z1119 u24 24),Z5155,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 Z1954 104),(R (R Z5776 u60 60) u124 124),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6841 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4284 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5286 u79 79) u103 103),Z1388,Z1388⟩,⟨Z2231,Z6008,Z2231,Z2231⟩,⟨Z3207,Z7105,Z3207,Z3207⟩⟩,⟨⟨Z580,(R Z4627 u103 103),Z580,Z580⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z6384,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3489,(R (R Z7320 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z931,Z4978,Z931,Z931⟩,⟨Z1733,(R Z5648 u120 120),Z1733,Z1733⟩,⟨(R u49 Z2590 49),(R Z6632 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3732,(R (R Z7576 u24 24) u88 88),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3739,Z7583,(R u1 Z11 1)⟩,⟨Z941,(R (R Z4999 u60 60) u124 124),Z941,Z941⟩,⟨Z1749,Z5665,Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z6664,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z175,(R (R Z4112 u60 60) u124 124),Z7756,Z175⟩,⟨(R Z1142 u88 88),Z5163,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1963 104),(R (R Z5787 u60 60) u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2845,Z6853,Z2845,Z2845⟩⟩,⟨⟨Z475,Z4336,Z475,Z475⟩,⟨Z1395,(R (R Z5291 u79 79) u103 103),Z1395,Z1395⟩,⟨(R Z2237 u108 108),Z6024,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3235,(R (R Z7113 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨Z585,(R Z4644 u103 103),Z585,Z585⟩,⟨(R u29 Z1502 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z6412,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3500,(R (R (R Z7336 u24 24) u88 88) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3827,(R (R (R Z7645 u24 24) u88 88) u108 108),Z35⟩,⟨Z991,(R (R (R Z5051 u60 60) u120 120) u124 124),Z991,Z991⟩,⟨(R Z1813 u103 103),Z5700,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2664,(R Z6741 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),(R Z4159 u103 103),Z7841,(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),(R Z5199 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,(R Z5831 u103 103),Z2083,Z2083⟩,⟨(R Z2967 u60 60),(R (R Z6947 u24 24) u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z503,Z4463,Z503,Z503⟩,⟨Z1419,Z5325,Z1419,Z1419⟩,⟨(R Z2267 u60 60),Z6154,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3278,Z7134,Z3278,Z3278⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4699 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),Z5522,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3582,Z7490,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u65 Z67 65)⟩,⟨Z1029,Z5077,Z1029,Z1029⟩,⟨(R u104 Z1845 104),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨(R Z295 u72 72),(R Z4207 u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1329,(R Z5230 u79 79),Z1329,Z1329⟩,⟨Z2160,(R (R Z5860 u60 60) u124 124),Z2160,Z2160⟩,⟨Z3041,Z6986,Z3041,Z3041⟩⟩,⟨⟨Z535,(R (R Z4544 u60 60) u124 124),Z535,Z535⟩,⟨(R Z1461 u124 124),Z5375,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R Z7208 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4731,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1583 93),(R Z5564 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,Z7512,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4055 u79 79),Z7691,(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z5128,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R Z5749 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R (R Z6824 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z354 8),(R (R (R Z4243 u60 60) u79 79) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1355,(R (R (R Z5265 u60 60) u79 79) u124 124),Z1355,Z1355⟩,⟨Z2194,Z5966,Z2194,Z2194⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7084,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4592 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6288,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3422,(R Z7258 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4947,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5605 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),Z6564,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,Z7557,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7599,(R u65 Z21 65)⟩,⟨Z960,Z5024,Z960,Z960⟩,⟨Z1760,Z5673,Z1760,Z1760⟩,⟨(R u113 Z2615 113),Z6694,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z182,(R Z4123 u79 79),(R Z7778 u108 108),Z182⟩,⟨(R Z1147 u88 88),(R (R Z5175 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(R (R Z5808 u60 60) u124 124),Z1969,Z1969⟩,⟨(R (R Z2866 u24 24) u40 40),(R Z6866 u108 108),(R (R Z2866 u24 24) u40 40),(R (R Z2866 u24 24) u40 40)⟩⟩,⟨⟨Z485,(R (R Z4358 u60 60) u124 124),Z485,Z485⟩,⟨Z1404,(R (R Z5303 u79 79) u120 120),Z1404,Z1404⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨Z3246,(R (R Z7117 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z605,(R (R Z4662 u60 60) u124 124),Z605,Z605⟩,⟨(R u29 Z1506 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6424 u108 108),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3528,(R Z7346 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R (R Z7649 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z998,(R (R Z5055 u60 60) u124 124),Z998,Z998⟩,⟨Z1818,(R (R Z5705 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2677 u120 120),Z6748,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z255,Z4168,Z255,Z255⟩,⟨(R u29 Z1255 29),(R (R (R Z5205 u60 60) u79 79) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,(R (R Z6959 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z508,(R (R Z4504 u60 60) u124 124),Z508,Z508⟩,⟨(R Z1436 u60 60),Z5342,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2299 45),Z6170,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3293,(R Z7152 u108 108),Z3293,Z3293⟩⟩,⟨⟨Z714,(R (R (R Z4711 u60 60) u120 120) u124 124),Z714,Z714⟩,⟨(R u29 Z1554 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6468 u24 24) u88 88) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R (R Z7673 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),(R Z5084 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1851 104),Z5733,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2750,(R (R Z6806 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z299 u72 72),(R Z4214 u79 79),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1335,(R Z5234 u79 79),Z1335,Z1335⟩,⟨Z2171,(R Z5865 u120 120),Z2171,Z2171⟩,⟨(R Z3046 u124 124),(R Z7002 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z542,Z4552,Z542,Z542⟩,⟨(R Z1465 u124 124),Z5385,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z6248 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,Z7221,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z787 16),Z4910,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1604 u79 79),(R (R Z5574 u60 60) u124 124),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2529 49),Z6516,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3656,Z7517,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,Z7700,(R u65 Z126 65)⟩,⟨Z1095,Z5139,Z1095,Z1095⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨Z2797,(R (R Z6828 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),(R Z4250 u79 79),(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1359,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1359,Z1359⟩,⟨Z2205,Z5988,Z2205,Z2205⟩,⟨Z3181,Z7089,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z572 16),(R Z4608 u120 120),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1490 93),(R Z5439 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R (R Z6355 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩,⟨⟨Z906,(R (R Z4963 u60 60) u124 124),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3716,(R (R Z7568 u24 24) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R (R Z7633 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z970,(R (R (R Z5033 u60 60) u103 103) u124 124),Z970,Z970⟩,⟨Z1765,(R Z5681 u103 103),Z1765,Z1765⟩,⟨Z2644,Z6727,Z2644,Z2644⟩⟩,⟨⟨(R Z190 u72 72),Z4131,Z7783,(R Z190 u72 72)⟩,⟨(R Z1171 u24 24),(R Z5188 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1999 u40 40),(R (R Z5815 u60 60) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2927 113),Z6880,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z492,Z4399,Z492,Z492⟩,⟨Z1409,(R (R (R (R Z5307 u60 60) u79 79) u120 120) u124 124),Z1409,Z1409⟩,⟨Z2253,(R (R Z6122 u24 24) u88 88),Z2253,Z2253⟩,⟨Z3263,Z7122,Z3263,Z3263⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4682 u60 60) u124 124),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1510 29),(R Z5499 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2475 104),Z6434,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3536,Z7357,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R (R Z7654 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1005,(R (R Z5065 u79 79) u103 103),Z1005,Z1005⟩,⟨Z1826,Z5718,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6769,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R (R Z4180 u60 60) u124 124),Z267,Z267⟩,⟨(R u93 Z1293 93),(R Z5216 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨(R Z2995 u124 124),(R (R Z6973 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,(R Z4523 u103 103),Z512,Z512⟩,⟨Z1442,Z5353,Z1442,Z1442⟩,⟨(R u109 Z2313 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7160,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4716 u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5541,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R (R Z7503 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R (R Z7678 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),(R (R Z5099 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1860,Z5737,Z1860,Z1860⟩,⟨Z2769,Z6812,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4223 u79 79) u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1344,(R Z5252 u79 79),Z1344,Z1344⟩,⟨(R Z2183 u108 108),(R (R (R Z5869 u60 60) u120 120) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3050 u124 124),Z7030,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z558,Z4566,Z558,Z558⟩,⟨(R u29 Z1472 29),Z5397,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2334 45),Z6260,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R (R Z7232 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4929 u79 79) u103 103),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1639,Z5580,Z1639,Z1639⟩,⟨(R u113 Z2549 113),Z6536,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3675,Z7529,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4080,(R Z7715 u108 108),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z5148,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1948 u40 40),(R Z5767 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6833,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4272,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R (R Z5281 u79 79) u120 120),Z1370,Z1370⟩,⟨Z2212,Z5996,Z2212,Z2212⟩,⟨Z3197,Z7098,Z3197,Z3197⟩⟩,⟨⟨(R u16 Z577 16),Z4616,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩,⟨Z3465,Z7311,Z3465,Z3465⟩⟩,⟨⟨Z921,Z4974,Z921,Z921⟩,⟨Z1712,(R (R Z5640 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6594,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3726,(R (R Z7573 u24 24) u88 88),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z7638 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z985,(R (R Z5039 u60 60) u124 124),Z985,Z985⟩,⟨Z1791,Z5691,Z1791,Z1791⟩,⟨Z2651,(R (R Z6736 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z4150,Z7793,(R u1 Z195 1)⟩,⟨Z1193,(R Z5193 u79 79),Z1193,Z1193⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R (R Z5825 u60 60) u103 103) u124 124),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨(R u113 Z2939 113),Z6896,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z498,Z4420,Z498,Z498⟩,⟨Z1413,(R (R (R Z5311 u60 60) u79 79) u124 124),Z1413,Z1413⟩,⟨(R Z2263 u60 60),(R Z6142 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3268,(R Z7130 u108 108),Z3268,Z3268⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4691,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),Z6448,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3564,(R Z7377 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R (R Z7658 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1019,(R Z5072 u79 79),Z1019,Z1019⟩,⟨Z1833,Z5724,Z1833,Z1833⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z4188,Z291,Z291⟩,⟨Z1322,(R Z5220 u79 79),Z1322,Z1322⟩,⟨Z2156,Z5852,Z2156,Z2156⟩,⟨Z2999,(R (R Z6980 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z522,(R Z4538 u120 120),Z522,Z522⟩,⟨Z1450,(R Z5365 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2318 109),(R Z6208 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7168,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z750,(R (R Z4724 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1568 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R (R Z7508 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R (R Z7684 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),(R Z5111 u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1873 45),Z5745,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u120 120),(R (R Z6819 u24 24) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4238 u79 79) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,(R Z5257 u79 79),Z1350,Z1350⟩,⟨Z2187,Z5886,Z2187,Z2187⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7057,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z562,Z4583,Z562,Z562⟩,⟨(R u29 Z1481 29),Z5410,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2338 45),Z6272,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R Z7241 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4935 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z5586,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2553 113),Z6548,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,Z7537,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4094,Z7738,(R u8 Z158 8)⟩,⟨(R Z1121 u24 24),Z5156,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1957,(R (R Z5780 u60 60) u124 124),Z1957,Z1957⟩,⟨(R (R Z2838 u103 103) u120 120),Z6842,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z455,(R (R Z4302 u60 60) u124 124),Z455,Z455⟩,⟨Z1390,(R (R Z5287 u79 79) u103 103),Z1390,Z1390⟩,⟨Z2232,Z6012,Z2232,Z2232⟩,⟨Z3208,(R (R Z7108 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z581,(R (R (R Z4638 u60 60) u103 103) u124 124),Z581,Z581⟩,⟨(R u93 Z1498 93),(R Z5460 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R (R Z6402 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3493,Z7323,Z3493,Z3493⟩⟩,⟨⟨Z932,(R Z4983 u103 103),Z932,Z932⟩,⟨Z1734,(R (R Z5650 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R Z6636 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3733,(R (R Z7577 u24 24) u88 88),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25830 ok25830)
