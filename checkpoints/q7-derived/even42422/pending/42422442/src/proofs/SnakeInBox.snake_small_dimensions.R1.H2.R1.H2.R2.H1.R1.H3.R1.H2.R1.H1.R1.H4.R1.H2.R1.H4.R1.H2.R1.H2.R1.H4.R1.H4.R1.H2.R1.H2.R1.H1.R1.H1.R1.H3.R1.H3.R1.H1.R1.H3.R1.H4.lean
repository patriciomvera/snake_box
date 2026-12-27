import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s10661 : Store4 := (node (node (node (node (node (lf 155653) (lf 4362592303) (lf 116561118134336) (lf 155653)) (node (lf 122889) (lf 135804250415303) (lf 1130522266074546232) (lf 122889)) (node (lf 1269899) (lf 16577847527) (lf 135253218738246) (lf 1269899)) (node (lf 31339638464533) (lf 3408159) (lf 31339638464533) (lf 31339638464533))) (node (node (lf 10000375941) (lf 1441187619047702584) (lf 1130531058946473992) (lf 10000375941)) (node (lf 117108525703317) (lf 1827027) (lf 1130538760896692312) (lf 117108525703317)) (node (lf 15369412773) (lf 909359) (lf 15369412773) (lf 15369412773)) (node (lf 135801968418983) (lf 3408193) (lf 135801968418983) (lf 135801968418983))) (node (node (lf 11208417415) (lf 13356277897) (lf 1130504671472320532) (lf 11208417415)) (node (lf 100615985504407) (lf 2097368) (lf 135249057988616) (lf 100615985504407)) (node (lf 1908921) (lf 7986667575) (lf 1908921) (lf 1908921)) (node (lf 12416639129) (lf 3342697) (lf 12416639129) (lf 12416639129))) (node (node (lf 10537246853) (lf 5839167571) (lf 16845946950) (lf 10537246853)) (node (lf 48929945346057) (lf 6778560549) (lf 118757188632596) (lf 48929945346057)) (node (lf 11745452199) (lf 25636487230) (lf 11745452199) (lf 11745452199)) (node (lf 4362575917) (lf 116558702215196) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 1204359) (lf 4228309023) (lf 1753174) (lf 1204359)) (node (lf 12013707411) (lf 8191327264458147414166) (lf 1130537659237564472) (lf 12013707411)) (node (lf 103364630364308) (lf 15503777959) (lf 135255768875116) (lf 103364630364308)) (node (lf 134702591025301) (lf 3309861) (lf 134702591025301) (lf 134702591025301))) (node (node (lf 13221798021) (lf 17248559293) (lf 1130484879725854732) (lf 13221798021)) (node (lf 7822230220957885309074) (lf 2056395) (lf 1130538762373087342) (lf 7822230220957885309074)) (node (lf 12282355879) (lf 131407344877742) (lf 12282355879) (lf 12282355879)) (node (lf 9076653869361651925142) (lf 3162439) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 1188963496369373188) (lf 127556637982856) (lf 1130534358286712852) (lf 1188963496369373188)) (node (lf 100615985488007) (lf 1990885) (lf 135249326424076) (lf 100615985488007)) (node (lf 11745452171) (lf 135805122822326) (lf 11745452171) (lf 11745452171)) (node (lf 12953526425) (lf 3187075) (lf 12953526425) (lf 12953526425))) (node (node (lf 3154370575) (lf 64327135043605) (lf 16509747227) (lf 3154370575)) (node (lf 48932092846101) (lf 16443547813) (lf 118757322850326) (lf 48932092846101)) (node (lf 16040452239) (lf 3178761) (lf 16040452239) (lf 16040452239)) (node (lf 8389107765) (lf 95668115193886) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 1409359877) (lf 516127) (lf 1130485978969063432) (lf 1409359877)) (node (lf 29139004497941) (lf 189121973370904) (lf 1130533261996294212) (lf 29139004497941)) (node (lf 1288063580369010702) (lf 197919140266084) (lf 17181884534) (lf 1288063580369010702)) (node (lf 9002857885867424759972) (lf 3326247) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 2617434119) (lf 1459221260487139332) (lf 1130537656284774412) (lf 2617434119)) (node (lf 1237015) (lf 8389369885) (lf 81372987424776) (lf 1237015)) (node (lf 11208532105) (lf 68727329169461) (lf 11208532105) (lf 11208532105)) (node (lf 31339772813337) (lf 3539285) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 1253513) (lf 1663115) (lf 1130511268676403222) (lf 1253513)) (node (lf 7896026202252887867526) (lf 133056612319460) (lf 101164599672846) (lf 7896026202252887867526)) (node (lf 11611234445) (lf 2056427) (lf 11611234445) (lf 11611234445)) (node (lf 1548459) (lf 3359103) (lf 1548459) (lf 1548459))) (node (node (lf 96217938911371) (lf 134704738771093) (lf 1130522264866586662) (lf 96217938911371)) (node (lf 119307280507029) (lf 7986815079) (lf 7305658333195195957270) (lf 119307280507029)) (node (lf 1581231) (lf 3457297) (lf 1581231) (lf 1581231)) (node (lf 12953559197) (lf 138549069316126) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 2483200005) (lf 12819292335) (lf 1130504670667014152) (lf 2483200005)) (node (lf 86321931657363) (lf 1777877) (lf 1130533262130511942) (lf 86321931657363)) (node (lf 1315106069726666756) (lf 15906726059) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 31339772698647) (lf 3211577) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 10134560903) (lf 1468229559387742214) (lf 1130522263255973902) (lf 10134560903)) (node (lf 84023517546404981246148614) (lf 17248805081) (lf 101164197019656) (lf 84023517546404981246148614)) (node (lf 1515685) (lf 1103514964915290292) (lf 1515685) (lf 1515685)) (node (lf 106115288719541) (lf 3514795) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 7453250302387237781643) (lf 909383) (lf 1130538756467507222) (lf 7453250302387237781643)) (node (lf 13745439023113) (lf 7047258181) (lf 135249460641806) (lf 13745439023113)) (node (lf 15906218125) (lf 1153060609606975676) (lf 15906218125) (lf 15906218125)) (node (lf 2056371) (lf 3506559) (lf 2056371) (lf 2056371))) (node (node (lf 95668115988618) (lf 1761367) (lf 1130537658029604902) (lf 95668115988618)) (node (lf 253979) (lf 7986798631) (lf 130854232637496) (lf 253979)) (node (lf 12282388627) (lf 3391773) (lf 12282388627) (lf 12282388627)) (node (lf 12684992669) (lf 1474612) (lf 12684992669) (lf 12684992669))))) (node (node (node (node (lf 1106053) (lf 4362592287) (lf 1572928) (lf 1106053)) (node (lf 106505) (lf 119311441649815) (lf 1130531062167699512) (lf 106505)) (node (lf 10478164998020038606868) (lf 16040911047) (lf 130856380121176) (lf 10478164998020038606868)) (node (lf 64325255864357) (lf 3473695) (lf 64325255864357) (lf 64325255864357))) (node (node (lf 11074117765) (lf 1441187619047702584) (lf 1130534357481406472) (lf 11074117765)) (node (lf 117110136316053) (lf 2056415) (lf 1130537662458789992) (lf 117110136316053)) (node (lf 1026919682631049348) (lf 16040935654) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 135802505322663) (lf 3522881) (lf 135802505322663) (lf 135802505322663))) (node (node (lf 13355901063) (lf 15638143173) (lf 1130512368053829652) (lf 13355901063)) (node (lf 118208171548823) (lf 843877) (lf 7305658325498614562824) (lf 118208171548823)) (node (lf 1908873) (lf 135805928259798) (lf 1908873) (lf 1908873)) (node (lf 12953526453) (lf 3285391) (lf 12953526453) (lf 12953526453))) (node (node (lf 11611119757) (lf 1089988771796639890) (lf 16846094424) (lf 11611119757)) (node (lf 48932092846103) (lf 16443613413) (lf 134150351650836) (lf 48932092846103)) (node (lf 11745452175) (lf 17249050817) (lf 11745452175) (lf 11745452175)) (node (lf 4362575901) (lf 1277980) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 1204363) (lf 516151) (lf 2064508) (lf 1204363)) (node (lf 14161191059) (lf 9076798002144061571222) (lf 1130538758749208632) (lf 14161191059)) (node (lf 103364630364300) (lf 9076870068535266164902) (lf 135255903092846) (lf 103364630364300)) (node (lf 103915996881045) (lf 3162407) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 1543577607) (lf 17248559289) (lf 1130494775330652172) (lf 1543577607)) (node (lf 7822230218758660702340) (lf 1126021966727823514) (lf 1130538762775740532) (lf 7822230218758660702340)) (node (lf 100617059360903) (lf 16577896691) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076626847213796245654) (lf 3211591) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10268778631) (lf 127557845958792) (lf 1130538756333289492) (lf 10268778631)) (node (lf 118209782210711) (lf 1925351) (lf 81373390077966) (lf 118209782210711)) (node (lf 1053937981860438154) (lf 1112522164304265398) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 864792845495992472) (lf 3219847) (lf 864792845495992472) (lf 864792845495992472))) (node (node (lf 253967) (lf 102762974726248130400632852) (lf 1130504672680280102) (lf 253967)) (node (lf 48932092846089) (lf 15369543845) (lf 130851950936086) (lf 48932092846089)) (node (lf 8781505959233624260750) (lf 3211529) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 4094009373) (lf 100066161770526) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 2483101701) (lf 12953575607) (lf 10402988040) (lf 2483101701)) (node (lf 46731190542357) (lf 14564384981) (lf 1130538759554515012) (lf 46731190542357)) (node (lf 855771350710796430) (lf 197919140266084) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9002857885867424759956) (lf 3408175) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 4764917767) (lf 1745093) (lf 1130538755796418572) (lf 4764917767)) (node (lf 47830836387863) (lf 1827031) (lf 82472499068936) (lf 47830836387863)) (node (lf 1515687) (lf 1135041812513980628) (lf 1515687) (lf 1515687)) (node (lf 35737953558553) (lf 3359063) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 9597722763) (lf 15906414733) (lf 1130512368188047382) (lf 9597722763)) (node (lf 7896026205551489900678) (lf 1876069) (lf 108861181181966) (lf 7896026205551489900678)) (node (lf 11611185293) (lf 2072701) (lf 11611185293) (lf 11611185293)) (node (lf 2056381) (lf 3383707) (lf 2056381) (lf 2056381))) (node (node (lf 96217938911367) (lf 134704470204565) (lf 1130531060959739942) (lf 96217938911367)) (node (lf 972878684850667656) (lf 7047274567) (lf 135250937036836) (lf 972878684850667656)) (node (lf 1581229) (lf 3277079) (lf 1581229) (lf 1581229)) (node (lf 12685058221) (lf 1409068) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 4630683653) (lf 12819292319) (lf 1130511267736879112) (lf 4630683653)) (node (lf 99516339626131) (lf 14564368537) (lf 1130534361642156102) (lf 99516339626131)) (node (lf 1315106070263537668) (lf 15772246187) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 65424767508519) (lf 3391803) (lf 65424767508519) (lf 65424767508519))) (node (node (lf 10134610055) (lf 126458200121478) (lf 1130534357884059662) (lf 10134610055)) (node (lf 87421443301523) (lf 1818840) (lf 108860778528776) (lf 87421443301523)) (node (lf 1351817) (lf 9298262528114529304756) (lf 1351817) (lf 1351817)) (node (lf 12416639157) (lf 3178857) (lf 12416639157) (lf 12416639157))) (node (node (lf 1155085) (lf 581647) (lf 16845684774) (lf 1155085)) (node (lf 31337759301653) (lf 7047258149) (lf 17181032462) (lf 31337759301653)) (node (lf 1433647) (lf 1153060609606910140) (lf 1433647) (lf 1433647)) (node (lf 2056347) (lf 3539327) (lf 2056347) (lf 2056347))) (node (node (lf 95668115988614) (lf 65426915254343) (lf 1130538757541249062) (lf 95668115988614)) (node (lf 1286299) (lf 6912794663) (lf 135252279214136) (lf 1286299)) (node (lf 16308953267) (lf 3440925) (lf 16308953267) (lf 16308953267)) (node (lf 16980091053) (lf 105565330604086) (lf 16980091053) (lf 16980091053))))) (node (node (node (node (lf 1204357) (lf 532543) (lf 138551351017536) (lf 1204357)) (node (lf 149534520999944) (lf 135804250415255) (lf 1130533261190987832) (lf 149534520999944)) (node (lf 10478164998020038606860) (lf 16577781959) (lf 135254426697816) (lf 10478164998020038606860)) (node (lf 99517816152213) (lf 3490079) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 11074183301) (lf 1441187619047702584) (lf 1130537656016338952) (lf 11074183301)) (node (lf 6641530511650192507012) (lf 1826971) (lf 1130538761970434152) (lf 6641530511650192507012)) (node (lf 1324114368627269638) (lf 16040935598) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7010591510958326464662) (lf 3547567) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 13356032135) (lf 14564237449) (lf 1130522263658627092) (lf 13356032135)) (node (lf 100615582834823) (lf 1892581) (lf 78074720927756) (lf 100615582834823)) (node (lf 1044936279761125512) (lf 135805928259766) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 106115288703129) (lf 3482023) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 774704907278172292) (lf 1744981) (lf 16846225512) (lf 774704907278172292)) (node (lf 31337759285257) (lf 15906676901) (lf 135249863294996) (lf 31337759285257)) (node (lf 12819226791) (lf 17249042624) (lf 12819226791) (lf 12819226791)) (node (lf 8389140541) (lf 138548935098396) (lf 8389140541) (lf 8389140541)))) (node (node (node (lf 80273610948740) (lf 4228243487) (lf 1130480481410842632) (lf 80273610948740)) (node (lf 7748434236364146507923) (lf 1777753) (lf 1130512371275055172) (lf 7748434236364146507923)) (node (lf 846763051944411276) (lf 1908841) (lf 135256305746036) (lf 846763051944411276)) (node (lf 134702322458773) (lf 3260711) (lf 134702322458773) (lf 134702322458773))) (node (node (lf 2617319431) (lf 1153027620231151800) (lf 1130512367516958732) (lf 2617319431)) (node (lf 7822230220957683957892) (lf 8389369941) (lf 76974940848136) (lf 7822230220957683957892)) (node (lf 1035927981531652230) (lf 16443662515) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9076653869361651826838) (lf 3260743) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 1122439) (lf 127557845942408) (lf 1130494776001740822) (lf 1122439)) (node (lf 7895918115861830975622) (lf 1990887) (lf 82472901722126) (lf 7895918115861830975622)) (node (lf 59926403964965) (lf 2072827) (lf 59926403964965) (lf 59926403964965)) (node (lf 11584834534455200006170) (lf 3391869) (lf 11584834534455200006170) (lf 11584834534455200006170))) (node (node (lf 385039) (lf 134704738771141) (lf 1130511269750145062) (lf 385039)) (node (lf 10330573028832560988180) (lf 1892455) (lf 135249997512726) (lf 10330573028832560988180)) (node (lf 1433773) (lf 3293449) (lf 1433773) (lf 1433773)) (node (lf 8389107741) (lf 105563719991326) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 4630585349) (lf 12953575599) (lf 16845438984) (lf 4630585349)) (node (lf 46732801155093) (lf 1777879) (lf 1130522267014070342) (lf 46732801155093)) (node (lf 999903581552459926) (lf 24160051302) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9002857884217955877012) (lf 3457327) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 4765048839) (lf 1613957) (lf 1130494775464869902) (lf 4765048839)) (node (lf 47832447000599) (lf 1826975) (lf 6124994647185017716744) (lf 47832447000599)) (node (lf 1368201) (lf 1135041812513980596) (lf 1368201) (lf 1368201)) (node (lf 35737953542169) (lf 3277145) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 11476770955) (lf 13557596300) (lf 1130531059885998102) (lf 11476770955)) (node (lf 7896026205551422750854) (lf 7315726437) (lf 118756785979406) (lf 7896026205551422750854)) (node (lf 15906218149) (lf 1711436585662906428) (lf 15906218149) (lf 15906218149)) (node (lf 1564851) (lf 3408255) (lf 1564851) (lf 1564851))) (node (node (lf 86871016292486) (lf 972894631594852500) (lf 1130533259983028262) (lf 86871016292486)) (node (lf 972878684850651272) (lf 7047274535) (lf 135251071254566) (lf 972878684850651272)) (node (lf 3691421747) (lf 3424537) (lf 3691421747) (lf 3691421747)) (node (lf 12685058205) (lf 138550008840236) (lf 12685058205) (lf 12685058205)))) (node (node (node (lf 4630814725) (lf 12819226783) (lf 1130512367248523272) (lf 4630814725)) (node (lf 86321931657349) (lf 14564368537) (lf 1130538759688732742) (lf 86321931657349)) (node (lf 12148121765) (lf 1135037413930598572) (lf 12148121765) (lf 12148121765)) (node (lf 65424767508503) (lf 3350935) (lf 65424767508503) (lf 65424767508503))) (node (node (lf 11208351879) (lf 14564253893) (lf 1130538755930636302) (lf 11208351879)) (node (lf 100615582834835) (lf 17181688024) (lf 118756383326216) (lf 100615582834835)) (node (lf 1908901) (lf 1135041811574325428) (lf 1908901) (lf 1908901)) (node (lf 12953526455) (lf 3211625) (lf 12953526455) (lf 12953526455))) (node (node (lf 3020136461) (lf 909327) (lf 16845832248) (lf 3020136461)) (node (lf 48929945346069) (lf 7852564549) (lf 82473304375316) (lf 48929945346069)) (node (lf 61026049777679) (lf 1139548161054703804) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224227824150015983770) (lf 100065759117336) (lf 9224227824150015983770) (lf 9224227824150015983770))) (node (node (lf 1006739465) (lf 48934106488855) (lf 1130511270958104632) (lf 1006739465)) (node (lf 1302683) (lf 16577798375) (lf 135253084520516) (lf 1302683)) (node (lf 1089971177462849682) (lf 3522845) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16980091037) (lf 1490998) (lf 16980091037) (lf 16980091037))))) (node (node (node (node (lf 1138823) (lf 4228309039) (lf 1736788) (lf 1138823)) (node (lf 10134659219) (lf 135804116066455) (lf 1130534360702631992) (lf 10134659219)) (node (lf 86321998758028) (lf 16577781927) (lf 135255500439656) (lf 86321998758028)) (node (lf 134702322573461) (lf 3195173) (lf 134702322573461) (lf 134702322573461))) (node (node (lf 13221666949) (lf 175926223028284) (lf 1130538755527983112) (lf 13221666949)) (node (lf 7822122132367603810436) (lf 2056403) (lf 1130537662727225452) (lf 7822122132367603810436)) (node (lf 1324114369164140550) (lf 16040902830) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 9076653869361651925158) (lf 3195205) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 1122313) (lf 118760544960648) (lf 1130533258775068692) (lf 1122313)) (node (lf 100615985488019) (lf 1925349) (lf 101164465455116) (lf 100615985488019)) (node (lf 3154485291) (lf 135805928128694) (lf 3154485291) (lf 3154485291)) (node (lf 12416622745) (lf 3449251) (lf 12416622745) (lf 12416622745))) (node (node (lf 1171471) (lf 64327403610181) (lf 16846258284) (lf 1171471)) (node (lf 48929945329673) (lf 16443547845) (lf 101165136543766) (lf 48929945329673)) (node (lf 16040452263) (lf 3547567) (lf 16040452263) (lf 16040452263)) (node (lf 4094074909) (lf 95668115193886) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 872488965) (lf 516143) (lf 1130481580922486792) (lf 872488965)) (node (lf 1220629) (lf 48934106603545) (lf 1130531062973005892) (lf 1220629)) (node (lf 1288063580369010710) (lf 197919140266084) (lf 17181868148) (lf 1288063580369010710)) (node (lf 6936804533563976614036) (lf 3309863) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 4764803079) (lf 178127595151364) (lf 1130531059214909452) (lf 4764803079)) (node (lf 7822230220957885309060) (lf 6241820701) (lf 78074452492296) (lf 7822230220957885309060)) (node (lf 1368229) (lf 16577880275) (lf 1368229) (lf 1368229)) (node (lf 35737953558581) (lf 3293511) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1122437) (lf 1925323) (lf 1130504671606538262) (lf 1122437)) (node (lf 7896026205551489900690) (lf 1990891) (lf 8781325797102559870990) (lf 7896026205551489900690)) (node (lf 59927477723173) (lf 2056435) (lf 59927477723173) (lf 59927477723173)) (node (lf 1548467) (lf 3416479) (lf 1548467) (lf 1548467))) (node (node (lf 3154370575) (lf 119311307415701) (lf 1130512369261789222) (lf 3154370575)) (node (lf 84122774184073) (lf 7449944167) (lf 17181098006) (lf 84122774184073)) (node (lf 12953444525) (lf 3326217) (lf 12953444525) (lf 12953444525)) (node (lf 12953559221) (lf 1294366) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 4630618117) (lf 12953575583) (lf 1130494775062216712) (lf 4630618117)) (node (lf 46732801187861) (lf 14564384921) (lf 1130531063107223622) (lf 46732801187861)) (node (lf 999903581552459918) (lf 24160051300) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1499191) (lf 3178809) (lf 1499191) (lf 1499191))) (node (node (lf 9597689991) (lf 1630279) (lf 1130512367651176462) (lf 9597689991)) (node (lf 47832447049751) (lf 14967038111) (lf 7305586267904576503816) (lf 47832447049751)) (node (lf 1908903) (lf 1135041812513849524) (lf 1908903) (lf 1908903)) (node (lf 1405154423445291032) (lf 3318163) (lf 1405154423445291032) (lf 1405154423445291032))) (node (node (lf 11476787339) (lf 15839346828) (lf 1130537656955863062) (lf 11476787339)) (node (lf 1253401) (lf 7852597349) (lf 130851414065166) (lf 1253401)) (node (lf 12684992653) (lf 141304224719085) (lf 12684992653) (lf 12684992653)) (node (lf 2056383) (lf 3473791) (lf 2056383) (lf 2056383))) (node (node (lf 95667109314694) (lf 1098997070630109332) (lf 1130534359494672422) (lf 95667109314694)) (node (lf 237595) (lf 7986798663) (lf 118759604551736) (lf 237595)) (node (lf 12282405043) (lf 3375389) (lf 12282405043) (lf 12282405043)) (node (lf 16980091061) (lf 1425454) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 10000343173) (lf 1581121) (lf 1130522262853320712) (lf 10000343173)) (node (lf 99516339658901) (lf 1777817) (lf 1130531064315183192) (lf 99516339658901)) (node (lf 12148056197) (lf 1957999) (lf 12148056197) (lf 12148056197)) (node (lf 65424633159703) (lf 3375425) (lf 65424633159703) (lf 65424633159703))) (node (node (lf 13355835527) (lf 15637995717) (lf 1130494775867523092) (lf 13355835527)) (node (lf 87421443301511) (lf 2097374) (lf 130851011411976) (lf 87421443301511)) (node (lf 1515657) (lf 2023543) (lf 1515657) (lf 1515657)) (node (lf 106115288719513) (lf 3309929) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10537246859) (lf 7449665551) (lf 16845930564) (lf 10537246859)) (node (lf 31337759301641) (lf 7852564517) (lf 101165002326036) (lf 31337759301641)) (node (lf 11142328850567594852366) (lf 25636552766) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 4362575925) (lf 1245208) (lf 4362575925) (lf 4362575925))) (node (node (lf 122893) (lf 12618104419557713788950) (lf 1130512370469748792) (lf 122893)) (node (lf 1269907) (lf 15638257863) (lf 130855172161606) (lf 1269907)) (node (lf 1482805) (lf 3359007) (lf 1482805) (lf 1482805)) (node (lf 4362592311) (lf 138550679928886) (lf 4362592311) (lf 4362592311))))))
set_option maxRecDepth 524288 in
private def p10661 : Prog := (q (q (ReplayFast.packedGroup 6 0x14f2039c0bf0aa501c60398070822f045c02b854680e301c4006424f849e09440a54547815e045c01d80768017002c068453d80d603e228cc06b0a3114e610d81dc872b02dc087405d85620172014c0290a710d5617a837283f700b41ca410185ae04020acc1fb02b10bee0f382fa85c700b42a5420b84160b8a156c01d0a8d08c615683548037006c11841cd807207320c3c217073505f60c3817c8a6f00a429e451b856a0a6c15e435f84220d7a28bc1290a6d13c600982db06d905f6044817c89c302cc05a83ea896f04e40c9438982ae0492170c1990a41075617080e503aa0e22170c2e109c109f628b8224840f038413e8206828f00940a3410185e20c4a07fc0ff020200321cac0eb00910ade1ed80210969051e0c684b6820b051c03681048197086c15b80cb015d07ae126824705fe08ea061c2b7018602ba082c20f06420e5202ec1eb00ba0412261c1fd06b112de1748122896b07f428a429785660a5c15d41c583de0714116432f84220d82131c32f04c50f2617482e5025904260fe8108876304ac29b435583d20cc41aa411d823a063a1b8c33f016206aa1adc371076105661ed815906b5030615a80c0875b0ee407c439386420d821c1c34108110bee04880f685c70d041af42df842606fc116426985c60e0a019c26905be00d401984b485bf09a42618031096d09a6015802d005e13c2103c02d05f601241e48238839b03bc29a418385be060c0db41758076146a0afc2f5005a0eb40938175040e07341c9815e846309a4118432d85ea0c4a0bec32d02f915360108273001a017c0564339802a0122163c2cf058e0ce2187c1ad061d152e0ae83ac8a7314e4032454981b2012216fc18305bd151e170822e85bf0b7c08d439982ee06a20dbc399036d14be01b805305ed138600d818102350f161e283bc879f0bd41e5c01905b60f2a1e2c38702350ede18883b5877a0e9c11743af82d20d1a1d6c2f502490e96016854c85ef0bec01a83250a5e0492148c0330a95015602a814a84f70bdc13d8290865700c42a342dd832e1482118c2dd04610c5e0f8851485230eb41da8290862b0bf419542c3862e0b0c18a405984a20162191c3230aa10e7610d839b856a045a1bec2f509c10be617a82f8840300b41004111806a0e72081c0350a9103de07b810281f303e4088410581ee0412087c0f9021d0dc61d2837c86af0edc1d742e3878a0dc20e6c3cf07360732133c35705c6099a1c8c2cf06390a4e14980dc86bb00d41c8408d81fe0232083c0fb020d043607d810c86b30d341ac411381fa044a096c34d06b90116022812c8aa702ec006452185ea055c09343a9801601921c5c2f30716148429f438b87160ea40938239032e09e4068455186020d0a17cc15705f10dbe016831306de15321d1c3a30441147e022851e8a9f0b5c189454785ea151a2a6c01101ce01222a5c27d047114ce16b853e86df14cc1b742018336080417c432b86560d0a1cec27d05f60e742a4c1990721151601a8544873b0e7411c45478332049a2a2c2f7073a0be22a1c279059914be0ad8076873b0e741d741a3805e0bda0d0c1a103460772295c02d05f30be429743c1802a08c205cc01501710e4617d812685ef0bdc13d8238861f0efc1894157861e0e420a8c15702a207721cec3b7071d0dce16a831286530c041a582cf0651099e18e82cf066502e616e82670461000601580b9000201220cfc19f06e50c3e1ce83c1061d0db629f802f077e075602481ad876e0db20d5c1ab03aa06b2270c19b024e14ac18a43c3800603321b9c2f50062049a13bc3c306e5037615982ba81a7028413b40cf819e137c07384f6819f039407584e08013034c00480ce81b7037427084f701b613a206ec0dd09be038c26e40dd81d203742734541810e029219ec29905750cde19e82c9066d14fe17983128a7b0bac091453b86560b9c19a453985d6048c04d805f001914de10c81a48a6b021c0664395872a057a299c39d07810d2604380aa868f014c03b42cd868e0b341a4410b81f6042a298c2b5057514be0cd81268a5b05dc0ee40a7804e029a295c32507750f261d483c906d101d6004800b00e914a6168834f065e0aaa291c3c907510e5e16c822e8033060416d80190235083616c8312840306dc1c583c9072d030610d80c080df03e4106806f022104561008522815f03f408a40a98152001405743c7808614a21bac3c706e914a614383050475046616d81188a4f05ec0ee452582ee069a291c1e5044d0e661c383988a430f241dd43cb86260ef41c3c3cb070d0596012818d01550166080805882c305940b081dc876b0f0c1da451f861208ea096c3090259147607d851c87a70cac199435b869a0d6a1d3c3cb074d0ece1e983b287b703ec1ed451d83e2042a1edc1fd02150c8e16682cf06450e8e1d08379879e0de213fc26104fd0d9e07b82b102050c9e1e683a0813f07d404f8514818303f40608114864b0f241c5407b864a0b2c193407980f2001c03d422387b6088c1b383a2872b0e541b043d78382012c06280f2872b0f5c1e283948a37021c006411781fa045a08fc11f02890f361e783cc8a3303e410182270222145e1cf837f87a60dfa1dcc3d9070b0ee41c243d187a60f420fcc3d107a60e7a031c0fb00c607e4085410981f60284084451581f60422289c05101e9) (q (ReplayFast.packedGroup 6 0x6b41e0807d04ca063419d40c985b20d3c1a6846f065a0ef41d383c104ca0cca03ec47b089600b4072833880530d4415481db0546124c18f848c801f117401480c902020654000819b010e040c0ae800f05aa0b5c01984a6801f003c1b680d701d6079403e803b087106560cd8273032905760ae819c833f03ac231415d85aa0b5c0ae419d88ba0c3401480c90202066c081802f046e0d84176800105f21484196819707760c942918125047201b413c82cd061610cc21e803b075d040e1b084710206003c2158153028e11e429983bb0a46068c1ca410388e203ac081836d02aa0b5c0a384788337066c21f80110066040a0cdc169005e0d840cd8011088a1514225830104b211220cdc049033306b41df82c2832b0bac1a7834d066505a607580e50889040e238847501d60b541b64101805204041c9825b086a05a403d4101819200a41b082eb08ba00041a7834d02020c04142819906c20bb40e981d90206065429b815502a6066c0ce80e5010610a20cec02f009206b41df854f06aa129a0cdc00f002210a2081c36105da021c07881030776153c041835502bb10c412984a682070c941ae825b032e0964068803b0875040601480c9005e08dc1b082ed061a11741858101020612ac2a783bb064a04940ad807a82070bac1a7834d0331040601782f905aa0b5c019807b094e05b429b814702fe111c0728200819300a4175813b08ba0d3c1a68417019206641b0813b084a0b5c01a82f9084e09641808422819300d409d836105da107c2a2842705860eec192852306ba08e40cb854280530bac09d845d06a20aa40ed82a303ae07640148417083a0c7c05ac1a7084e066c1fe4029805202d40198498816b00a422e82eb06a20aa40ed82a3063e00cc23a8509005a0df2014c45d0002032411e836106060a8c17583510552076c18f804305aa0bb401480b508b500a616a836105da11ec25484a1005a0dcc07683bf02ba06b421e83a50106112c014843281930b5422e836105da0004237802d016a1274180849b01920eec1df8325035a049c1718197086e00ec0808495074a020c221842d0053054c029802882030a1416640c986c20bb41b940b582ae14aa018c287060a0d0a000c13b069e075c0ec81a5027a000420c846b0906113c01682f50062122c064847d041a0efc05a81ad08fe0ce418280e106960a0424040b585ea00b41dd83bf064a148c0d6835d047202d419c40c986c20c0424382a306a20aa40ed82eb063e096423f40318276000420c846b005a113c09e8483033e0e3c19281ad077600c40808489028e11040088548806304f4000848302aa121416a846b089e067c19283bb0659000609e8001006203242398455005a14ac06f838f035a040c19c848e820704f423980df020614dc0bf8200833309b41994103827a054c041842e819300040ec81d7034a0324226819d07f9032617880310a560c941dd837308ce00ce1a8834d006500c609e813b0842105c208803106f900ce0aa80c8800304f40ec81d7034a04ec1a780010066152c213403386a20aa41a781db0546040c226847b0056037c182831f06c20d2c174846d050211e419c847100660daa081c02d02060bb418282c50949040e0168351069e0d8416882d305d2040c13b834b0502066213bc2e108b106661a782a3054e0d141454103869e1154252848f0946037c1a5801500920a041b5849f00670e9c05c4001827a07640eb81a502760a241b08033069e00041a284268003040c000838882070d3c1a284588003066406f800102060cac24b4001869e0e341c78277035a00040248279002a0d2c2494389869e0e22144c28908de0e5623d83010727096423b428985da04ec019813d05120c042528427058b116419580df071e0c940d683bb010601242a78433002212ac0a9814708950a2609d8033027a07640eb81a506160e4c0cc841108aa0b3422982c505da0d3c151834d054e09e4144823907560d5c1d383bf0a9e115c199826d04ca114416c83c087270bb409d8127071a0e3c13b81ad06ae0b3413c823908a6107406f800087170ff40d9840287130d1423d437b858a0d0a1b0c351069e0bac168432f85e60bd4237429d85b214fa076c2f50711024e04980ed099909a615a8217015d02f60e080bc841f083c1c941e5806a0e2a0e3c305069501960208534800f001c001806481fb03f413440a3838e028c14e41d583c607941f2407f89a201fc26341ab835601fc04084ac8357131404184ae825700c4170400b800e002a062c0c5025606aa083c01503a903de01d80cc813b027408340bd817a03da083c061020d0c7e1828528863b084c0de822c853b0a74289422382f6069a0f3c205044506a60bc81a882d70dfc1e880f9065e019c18f816a81db03b41bd40f782f2145a052c1e7055e025c07b401f803e0292104c209072906260fb81890459065625b81948327064c01281908423084408740f9842203e202cc14900be0162110c1ff0441088e111836085cb0cbc10883ac81930b9418e40c78192031c00641898312130a1bac1e1044d03b61ba80ec8a73010c068426982ee14e2042c2690109152e18283448313062425a44cd855e133229ec2af03c6133604980f6876303141d8436780f213320f6c1ed06cd06160c281dc84ff00e40684251851e09fa05fc37f0406) (ReplayFast.packedGroup 6 0xdd400b839e801b017c030800c805b08740388112802f04a400b4029832e00a2015c2cd002100a61668341002100760f7852c803701b403583e680330ad406380ae802f0f441bf810f06e20d7a00ac29501b9004e021823a8023004427e80130a0e00642608015002e00a41b540178026004400c824d0492130404084d9007e005c01684f50612007200bc0110032130400d84fb09fa005c276801501021364024808301ca06fa00dc0130022006427e84c1002a141c00d83bd00530e9c1cb401b8026004400d84fd041a141a00ec02b04760a0c2764019802213f4009850705b200a41db801d003100a6009850705ea057a00dc0130332141a00cc13b09e5004e0a18119029e004427e801306d60e9c1564013826e13d4016801109fa011c01984ed020e055a008c0110222141a008c01109e6004c26080190a02096c26c802902bd004600984c10022006c2868273028e063403180510151006e00c850105e6004c26082450a0a006c276829106ae0efc299401b8026130400d813109e9006e00984c10022021c077801b0a1a0b5c01c801903ca140200dc27302c9006600982410981004e00984f3003204f428340138032141c009823f0a01004e00c85070282004c00c85070486141410384ed0102136401d80368033006427a8047003600f40ab4019808e00d400c84f2806b04e400884fb024e13cc04184c902a6051c28682d7025613b40cd814c8037006c28581670102136404180668037006c12c85008037004400d850b05de04bc2798035077e06b404084d9026613ec019808309da066c264401b83b608f4282801101d604bc0b384f3008a0b6c00981970306143404182c309920ef41df8387035a046c019817f09da021c2a640198052055a008c1810a02056c09f84fb01ce044428384e5048a130400880e500360dac0d68387077e00642a784f30a1a1444136836d05aa14240aa8266830308f4073415f826a13d20adc0e70222141c179823d0a0104fe0c0813909e604fc26081110a0e00a40a640e781ce13ec0af81110a0e039c27d81990a0a056c26084e505b607cc1b784f483e7039c0edc13309f5066617a8181826613d2073c0e70a020444283850502b61304272819909e6049c1e5818109ea0bbc0cb850b02ce01120ccc1110a0e14140ad84c109ca04bc27a81990749039e272815b0982044428380e709f6066400d40e78222141c272850502b61304073815f827213ca073c0e709e1056e09d84f30222141c2728135027e13d41e784fa822304440a1c14309810446088814d808e055a088c14d007a13d4088814e829b05340a7c13d09e5053601b8141826e13d208cc14109f504460a184c1002600ec01f84ed0a02081c08840378052141c0a184c1028213ec08c8013005a01241b4823f0a020bdc0298036823303ac088c2430a09019e1a384c8806f020c2644029806e132401484c105ea0b6c18883bb0a5e09042804029806e1324129850905b6019c234801306aa00a41de83bb02b60e1c19281190236053c0a6815f04b2140401f8346806f00dc04184c0806f0bd416d803704821404122850500a204fc27d8111079613b4272808703c9041e0418107037f13240cd84e4825b07f409640d1837e0b32002c00500060342086c2130219075e0fb80fc836306ec0d841b783c60e8c29e411d840a08c4193811c8303060400c80e9036d05ae0b5839e838f038c25e41b1825214920d1c27d021d06760f8810b0a2a05d6134819b030d029615a839b02ea02ba04bc2af012e02920cdc053004205d20cac2b503fa145408582b7073602bc029817482af136404084c0824f0bd401682db0026055c0938195009206c41e2832c832b0b6c187415785ea0b6c0ab4169835e0882017c02f04f5057617e834281b3139c25c80d909bd049600283c28243083c1dc806e823b077c0da82248207084c081410d83721492081c1b90731040610d80ae81f3080c1ba40ed837208b2052c0a506b609aa064c1fd0219030e0bb81b90426069205cc21d018502d60bb81f3023901f603580f8806700ac019403585b60c42019c01301be0122018c2b5057900a601680ec803700bc00880e50091005e01580df067100060978000801f0d3c1838342800304e4000813d08c9000622e80010276075c0ec800f0036105c20d8017083a0f1c05a401782760a7416c803505f2109c17a83bd07760e9c1928523024a049c11c815b032e09e4194842304be103c01d8347081a005c117401b801e006c22f801505b20ed414e401b801e1174000801b08da00b4014852b064a0eec17a837300661242014c48d069e124c0148287060a0b4c16e834a8037117400082d9019202e400d83a7077a0c4c196832f078e11ea00dc00108ba032405c82d9003606b41df832d0061006e000845d019202e4080807d020611e400d843e82070b641a7802d0a420ce40cb80e502d2110c14281c682030b6400a83c104ca000422e80c9017200940438031005a07ec2908339032e035c055812108c20d4415481db054614e418f8283094100c61a7846f006211ea05cc2d903ae076419f82f1034e0c4c1de83bb074e0c94295846f08f2010c05c801b08e210fc141808701e20342064c2d9002a032417883b681930ba416c835105520d3c0ed82a3069a0324168831f05da0c4c1de83bf074e))) (q (ReplayFast.packedGroup 6 0x8400d800305660ad40008075000a06ac0078173000d001600d800305660ad403a8213013206f40bc804f02e201ec01240018002001400d80030966003c00881cf02f2007c00d8013063a06f415c80da8023004415c84ee8023006c1098089026a0692002c01b002605dc07682b9000a007427480270021001615c82b30036004c25e80050021007600d82b3056a04ec0e680708003006c10982b300060ad415282a3008e000400e802f00ea00b40d5817702a2001a017c01b002606f4025402d80360004159801300060ad409285410112033a00ec2b30036004c000804700060ad415c829901da02a400e80e502e606f406c800700ea01fa00ec01b00060acc15a84dd010201d4265401b8012007415a801b020e0b92015c1e30a310076201806102da0fca004c2b507dd001601380a30026007400281b901d2017c04380090256019a004c1ef030e003407e400580260024002800b042e02940e180ce803b009c051801d0a62002200ec013082a104c01380a30372084c0bb801d01d2013c00680870976061c25780410646097c25f40278146009c1498409002600ac0dc802c8057004c134802b014e12cc0e1804a804f005401381030041009e16681350185009603b80b709ad004e00183de80230a3c2034003853e0144008824b0392000a006c05702c600ea001c003002a147c006801101ea03cc0438043078e004c06a82170a36071405680250289004e10981a7039e0b7a001c0150a3e0034008822b01ea03cc0438043078e14c4126800301aa08cc08680ac8023004c013817101ae01ec0838503002212fc01784fe804f0bf400a82c1007a0b341a180d1048e084c16780f507ae05cc013805901fe08a40b8809d00a5004e17f80150392004c079403d86c60b0201cc2b5020100de03083f2805b012c024400f82e6147402d8001001e01a4016400f809a00dc00a801707be0c5c28e800103e2067407d821302e20c740de803f00720a6415c800f007a05dc04f834306660b2c0c8805501b900e603d8079022601cc0438039097d013628e805b000200b4026806980d20214037404d802a005c0ce840907be13840ce8015005a05c400b80090a3a0004259804d068e01ec089806d099d012625981c70091022e0b880788003000400b83de80030054000408984560b02010c2cd01420042000c00101ae067400482cd08120044053817101020d9a000c0d70a3a0c5c01b81f1033a03ec109808d05320a540de822d0572003c0bb809b007a027c13183d30322000406e8153055605c4127400f804202ac08d8349011602240d2800f03420aac0b0815106360152046c1bd062e1474025819b011a020426a408d862e14740cd80eb0102134202fc19f08b9012e023804901be012a01bc36307b60b0405f805f018a00dc10a819d020e01ec03c801b09ad00de25a81f106b205f4138834d01f600dc0ee8171011903160f8831c817f0d8c0ac408d811a052a03bc25d04b2134a027c3c70a3e069a019c177021e04a40198193009e0c5408f400d801a102201dc07900ee00ec1344049897213dc07084e6800f04940038048813b093c02a825680e307bc04e403581e201c2011c1d30045000e0018034807300e413f839d019902f61fc81b5080502ee09184cc816f096c27f40b5856a0d8c15f40af87f2102c1988406814f138409340a187060ff204fc2c906f50256048809507c102760e1818e810706ec05a407389d6140c07184f880e309bc053404b81d613a201fc2cf00aa03ba016c17107ed008e0ec8001031d005e00682970811003604f83f9013a05c404e800d004600fc016804b03d2005a01fc02306a60d9400683fb04160f541ec83cd070a08c4200851b04120fb2011c00d004602bc04e8065007e012e06383ea807f077c00b4023801a027420283fb00ca082c1f683d9016e0e141084017807e0ff2006c09d002e00341a98365066e03dc20340178212028414d8365057a0a8413a80d305ce14ec0388334801b030404e801707e20f6c0b6800c802f018c20181df013a086400b810b03a204a401140178806027400683f50382005a011c20302d6089a006c023013a09e405e81c1001a012c1d880c5010601ca00bc205002d02be06383fe813b0fdc0318104813300e4066409784c2025a046c31901cd01ce0e0811080c302fc07c403f835e0322016c09d005a02ec01f8072805b087401680af01320184150808c81ef0cc428740c7841607e406340bf817e0e7a064c0b7019101d603a80f681db07bc0764105820a0fca046c1cf011904ae02180cc814f021c0534093851e024a011c1fd0792008a093c34107b9025e198809682470ddc1d98250806700cc07e411b869206a40554119867e043a020c103021a0104066411386420fa2088c129028903760c580dc80e30864038401d84260072014c2790051043e10c81b08193080c0d140238246009401180c881db084c076410786420fda077c21300a503a606784b1097203a425e40e7858e04b206ec0010309031e0ef8168810705ec0ae407182520704111406784660a641234065843a0652030c0990a290166164839080a70d3c29340498752033200cc1f50031011615882fa807f01c402c403d82060194086401982161454010821b0032014c1cd403786c6062201ac23503d500ce0a480c6802f) (q (ReplayFast.packedGroup 4 0xd8c04584da800b000c00083e300560fba001c00300020fbc03180368007003c201400180020f7c0608016800300040018403000a002c00881f7069a00341c580090196086c01c8007022d00460f081e307e6018c1f1400d8002000c2018005040a079c1128107074201941bc83e30a7a006a005c003080600141fc81df001a0f7c05e800b00ca041c0f3400d8006100c0ef80c107fa00840d781e70172041a005c00107c60fe400180d7017a024400581cb002a137a005c0010006100c0ef80cb0072102405880930035001600180050805000e0008003033a02d4009800b001a006419e80108033000400ac33d015100360008269030e06740f781b9001a03f41548023057600d40ba825480230cdc1fc8095015e138a005c001042e09a400181710a8e00540054005800a102c008801787fa0054014840880230004031803707de005c1ef801907f2047400d400580020754205801107c600141fe80c1019600e41ef84090162007408a83f705760cf41468407012e02ec08c83f8803b0f7c1f183a106f207b402e8045011e0fcc04183f8800b0f8c10f8011003a00141ef401d800207fc0d981b700370cf4203400586ca0012008c1d50a320fba004c34d03ad001e0dd8032800b0a7c01840018566102400d8013000202cc00440018566) (ReplayFast.packedGroup 1 0x50006000420183e307de001c205807d02420e041fb837902de01741f9400780020fbc03580050806))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10661 : (runProg 5 (evenMask 217) (s10661,get4 s10661 0) p10661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h40 h60 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u40 (R u39 (R u8 Z2034 8) 39) 40)
  have u36 := (R u40 (R u39 (R u8 Z2037 8) 39) 40)
  have u48 := (R u40 (R u39 (R u8 Z2039 8) 39) 40)
  have u56 := (R u40 (R u39 (R u8 Z2040 8) 39) 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u100 := (R (R (R (R (R Z5783 u36 36) u56 56) u60 60) u120 120) u124 124)
  have u102 := (R (R (R (R (R Z5811 u38 38) u56 56) u60 60) u120 120) u124 124)
  have u112 := (R (R (R (R (R Z5863 u48 48) u56 56) u60 60) u120 120) u124 124)
  have u63 := (R (R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124) u127 127)
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s10661 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u29 Z1555 29),(R (R Z5735 u60 60) u124 124),(R u1 Z5 1)⟩,⟨(R u40 (R u8 Z360 8) 40),Z2223,Z6508,(R u40 (R u8 Z360 8) 40)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u113 Z2612 113),(R (R Z7459 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1321,Z3462,Z1321,Z1321⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1627 u16 16) u24 24),Z6008,(R u65 Z66 65)⟩,⟨Z498,(R u109 Z2318 109),Z6648,Z498⟩,⟨(R u84 Z924 84),(R u63 (R u39 Z2807 39) 63),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1401,Z3615,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1848 100),Z6192,(R u65 Z128 65)⟩,⟨Z544,(R u112 (R (R (R Z2487 u80 80) u104 104) u110 110) 112),(R (R Z6791 u16 16) u80 80),Z544⟩,⟨(R u88 (R u84 Z1033 84) 88),(R u63 Z3018 63),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u84 Z1447 84),Z3800,(R u84 Z1447 84),(R u84 Z1447 84)⟩⟩,⟨⟨(R u102 Z291 102),(R u45 Z2084 45),(R (R Z6316 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z574,(R u49 Z2532 49),(R (R Z7195 u16 16) u80 80),Z574⟩,⟨(R u88 Z1175 88),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u29 Z1502 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u29 Z1565 29),(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),(R u65 Z25 65)⟩,⟨(R u65 Z440 65),Z2237,Z6524,(R u65 Z440 65)⟩,⟨(R (R Z720 u80 80) u110 110),(R u113 Z2617 113),(R (R Z7481 u16 16) u80 80),(R (R Z720 u80 80) u110 110)⟩,⟨Z1349,Z3495,Z1349,Z1349⟩⟩,⟨⟨(R u65 Z71 65),(R u88 Z1647 88),Z6036,(R u65 Z71 65)⟩,⟨Z508,(R u109 Z2325 109),Z6696,Z508⟩,⟨(R u84 Z967 84),(R (R Z2839 u103 103) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1409,Z3642,Z1409,Z1409⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R u100 Z1867 100) u104 104),Z6220,(R (R Z165 u20 20) u36 36)⟩,⟨Z555,(R u113 Z2508 113),(R (R Z6944 u16 16) u80 80),Z555⟩,⟨(R u93 Z1082 93),(R (R Z3050 u124 124) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u84 Z1456 84),Z3866,(R u84 Z1456 84),(R u84 Z1456 84)⟩⟩,⟨⟨(R u8 Z308 8),Z2156,(R (R Z6341 u16 16) u80 80),(R u8 Z308 8)⟩,⟨Z581,(R u113 Z2557 113),(R (R Z7300 u16 16) u80 80),Z581⟩,⟨(R u88 Z1184 88),Z3351,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u29 Z1507 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R u29 Z1569 29) 63),Z5968,(R u1 Z37 1)⟩,⟨Z471,(R (R (R Z2267 u36 36) u48 48) u60 60),Z6552,Z471⟩,⟨(R (R Z748 u16 16) u47 47),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z748 u16 16) u47 47)⟩,⟨Z1355,Z3506,Z1355,Z1355⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1736 u33 33) u36 36),Z6092,(R u1 Z102 1)⟩,⟨Z512,(R u45 Z2339 45),(R (R Z6749 u16 16) u80 80),Z512⟩,⟨(R u84 Z1018 84),Z2965,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1416,Z3715,Z1416,Z1416⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u109 (R u102 Z1906 102) 109),Z6256,(R u100 (R u84 Z187 84) 100)⟩,⟨Z562,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7071 u16 16) u80 80),Z562⟩,⟨(R u88 Z1124 88),(R u109 (R u93 Z3151 93) 109),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u93 Z1486 93),Z3880,(R u93 Z1486 93),(R u93 Z1486 93)⟩⟩,⟨⟨Z340,Z2178,Z6424,Z340⟩,⟨Z595,(R u49 Z2577 49),Z7323,Z595⟩,⟨(R u88 (R u84 Z1232 84) 88),Z3395,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u93 Z1529 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u93 Z1590 93),Z5988,(R u1 Z43 1)⟩,⟨Z486,(R u112 (R u100 Z2279 100) 112),Z6584,Z486⟩,⟨(R (R Z906 u17 17) u20 20),(R u113 Z2714 113),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1368,Z3582,Z1368,Z1368⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1789 u33 33) u36 36),Z6144,(R u65 Z116 65)⟩,⟨Z536,(R u112 Z2467 112),(R (R Z6782 u16 16) u80 80),Z536⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z2996 u124 124),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1440,Z3763,Z1440,Z1440⟩⟩,⟨⟨Z244,(R u40 (R u39 Z1983 39) 40),Z6288,Z244⟩,⟨Z567,(R u49 Z2525 49),(R (R Z7080 u16 16) u80 80),Z567⟩,⟨(R u88 Z1137 88),(R Z3207 u110 110),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u93 Z1495 93),Z3885,(R u93 Z1495 93),(R u93 Z1495 93)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z2189,Z6440,(R (R Z350 u72 72) u103 103)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u49 Z2590 49),(R (R Z7440 u16 16) u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1292 93),Z3452,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u93 Z1534 93),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u29 Z1556 29),(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),(R u65 Z19 65)⟩,⟨(R u40 (R u8 Z366 8) 40),Z2224,Z6512,(R u40 (R u8 Z366 8) 40)⟩,⟨(R Z694 u16 16),(R u113 Z2613 113),(R (R Z7470 u16 16) u80 80),(R Z694 u16 16)⟩,⟨Z1322,Z3464,Z1322,Z1322⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1628 u24 24) u64 64),Z6016,(R u65 Z67 65)⟩,⟨Z501,(R u109 Z2320 109),Z6664,Z501⟩,⟨(R Z934 u81 81),(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1404,Z3619,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z129 65),(R u100 Z1858 100),Z6200,(R u65 Z129 65)⟩,⟨Z545,(R u49 Z2490 49),Z6809,Z545⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z3046 u124 124) u127 127),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u84 Z1450 84),Z3823,(R u84 Z1450 84),(R u84 Z1450 84)⟩⟩,⟨⟨(R u102 Z293 102),(R Z2133 u97 97),(R (R Z6324 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z575,(R u113 Z2553 113),(R (R Z7199 u16 16) u80 80),Z575⟩,⟨(R u88 Z1177 88),(R u112 Z3306 112),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u29 Z1503 29),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 (R u29 Z1566 29) 63),(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),(R u65 Z28 65)⟩,⟨(R u65 Z441 65),Z2238,Z6528,(R u65 Z441 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z2626,(R (R Z7484 u16 16) u80 80),(R (R Z721 u80 80) u110 110)⟩,⟨Z1350,Z3498,Z1350,Z1350⟩⟩,⟨⟨(R u1 Z90 1),(R u88 Z1650 88),Z6052,(R u1 Z90 1)⟩,⟨Z509,(R (R u109 Z2328 109) u110 110),Z6704,Z509⟩,⟨Z979,(R u113 Z2921 113),Z979,Z979⟩,⟨Z1410,Z3644,Z1410,Z1410⟩⟩,⟨⟨(R u84 Z175 84),(R (R u100 Z1869 100) u104 104),Z6228,(R u84 Z175 84)⟩,⟨Z557,(R u113 Z2511 113),(R (R Z7038 u16 16) u80 80),Z557⟩,⟨(R Z1091 u81 81),(R Z3051 u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1462 u124 124),Z3868,(R Z1462 u124 124),(R Z1462 u124 124)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z2159,Z6408,(R u39 (R u8 Z309 8) 39)⟩,⟨Z585,(R u113 Z2558 113),(R (R Z7303 u16 16) u80 80),Z585⟩,⟨Z1200,Z3352,Z1200,Z1200⟩,⟨(R u29 Z1508 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u93 Z1580 93),(R (R Z5970 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z472,(R u112 Z2269 112),Z6564,Z472⟩,⟨(R Z771 u80 80),(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1356,Z3538,Z1356,Z1356⟩⟩,⟨⟨(R u1 Z103 1),(R u102 (R u100 Z1749 100) 102),Z6096,(R u1 Z103 1)⟩,⟨Z519,(R u112 (R u109 Z2409 109) 112),(R (R Z6764 u16 16) u80 80),Z519⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z2993 u124 124),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1419,Z3716,Z1419,Z1419⟩⟩,⟨⟨(R u65 Z221 65),(R u102 Z1969 102),Z6260,(R u65 Z221 65)⟩,⟨Z563,Z2522,(R (R Z7073 u16 16) u80 80),Z563⟩,⟨(R u88 Z1133 88),Z3158,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u93 Z1488 93),Z3881,(R u93 Z1488 93),(R u93 Z1488 93)⟩⟩,⟨⟨Z343,Z2182,Z6428,Z343⟩,⟨(R Z616 u80 80),(R u49 Z2578 49),(R (R Z7409 u16 16) u80 80),(R Z616 u80 80)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z3427,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u93 Z1531 93),(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u93 Z1591 93),Z5992,(R u1 Z44 1)⟩,⟨Z491,(R u112 Z2281 112),Z6588,Z491⟩,⟨(R (R Z907 u17 17) u20 20),(R u113 Z2726 113),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1369,Z3591,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1817 u97 97) u103 103),Z6156,(R u65 Z125 65)⟩,⟨Z539,(R u112 (R (R (R Z2483 u80 80) u104 104) u110 110) 112),(R (R Z6784 u16 16) u80 80),Z539⟩,⟨(R u88 (R u84 Z1027 84) 88),Z2997,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u84 Z1441 84),Z3793,(R u84 Z1441 84),(R u84 Z1441 84)⟩⟩,⟨⟨Z247,(R u40 (R u39 Z1984 39) 40),(R (R Z6300 u16 16) u80 80),Z247⟩,⟨Z568,(R u49 Z2526 49),(R (R (R Z7081 u16 16) u64 64) u80 80),Z568⟩,⟨Z1148,(R Z3208 u110 110),Z1148,Z1148⟩,⟨(R u93 Z1498 93),Z3886,(R u93 Z1498 93),(R u93 Z1498 93)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z2197,Z6444,(R (R Z351 u72 72) u103 103)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u49 Z2591 49),(R (R Z7442 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1293 93),Z3454,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u93 Z1535 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u29 Z1557 29) 63),(R (R Z5750 u60 60) u124 124),(R u65 Z21 65)⟩,⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z2225,Z6516,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R Z695 u16 16),(R u113 Z2615 113),(R (R Z7472 u16 16) u80 80),(R Z695 u16 16)⟩,⟨Z1341,Z3465,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1629 u16 16) u64 64),Z6020,(R u65 Z69 65)⟩,⟨Z506,(R u109 Z2321 109),Z6668,Z506⟩,⟨(R (R Z959 u17 17) u20 20),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1407,Z3620,Z1407,Z1407⟩⟩,⟨⟨(R u65 Z130 65),(R u100 Z1859 100),Z6208,(R u65 Z130 65)⟩,⟨Z546,(R u113 Z2506 113),(R (R Z6886 u16 16) u80 80),Z546⟩,⟨(R u84 Z1039 84),(R (R Z3047 u124 124) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1451,Z3830,Z1451,Z1451⟩⟩,⟨⟨(R Z294 u72 72),Z2136,(R (R Z6328 u16 16) u80 80),(R Z294 u72 72)⟩,⟨Z579,(R u113 Z2555 113),(R (R Z7200 u16 16) u80 80),Z579⟩,⟨(R u88 Z1179 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u29 Z1504 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u29 Z1567 29),Z5956,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z455,Z2242,Z6536,Z455⟩,⟨(R Z722 u110 110),Z2628,(R (R Z7486 u16 16) u80 80),(R Z722 u110 110)⟩,⟨Z1353,Z3503,Z1353,Z1353⟩⟩,⟨⟨(R u1 Z91 1),(R Z1655 u80 80),Z6068,(R u1 Z91 1)⟩,⟨Z510,(R u45 Z2335 45),(R (R Z6716 u16 16) u80 80),Z510⟩,⟨(R Z988 u81 81),(R u113 Z2928 113),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1411,Z3647,Z1411,Z1411⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),(R (R u100 Z1870 100) u104 104),Z6244,(R u100 (R u84 Z177 84) 100)⟩,⟨Z560,(R u113 Z2512 113),(R (R Z7053 u16 16) u80 80),Z560⟩,⟨Z1102,(R u109 (R u93 Z3141 93) 109),Z1102,Z1102⟩,⟨(R (R u29 Z1483 29) u61 61),Z3874,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z2176,Z6412,(R u39 (R u8 Z310 8) 39)⟩,⟨(R Z588 u16 16),Z2575,(R (R Z7305 u16 16) u80 80),(R Z588 u16 16)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z3357,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u29 Z1510 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u93 Z1581 93),(R (R Z5972 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z475,(R u112 (R u100 Z2273 100) 112),Z6576,Z475⟩,⟨(R Z773 u80 80),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1358,Z3540,Z1358,Z1358⟩⟩,⟨⟨(R u1 Z104 1),(R u102 (R u100 Z1751 100) 102),Z6120,(R u1 Z104 1)⟩,⟨Z522,(R u112 (R u109 Z2412 109) 112),Z6766,Z522⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z2994 u124 124),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1425,Z3729,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R u102 Z1972 102) u104 104) u110 110),Z6272,(R u65 Z226 65)⟩,⟨Z564,(R u49 Z2523 49),(R (R Z7075 u16 16) u80 80),Z564⟩,⟨(R u88 Z1134 88),(R (R Z3181 u61 61) u64 64),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u93 Z1489 93),Z3882,(R u93 Z1489 93),(R u93 Z1489 93)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z2184 u110 110),Z6432,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z617 u80 80),(R u49 Z2579 49),(R (R Z7421 u16 16) u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1255 29),Z3434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u93 Z1532 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u93 Z1593 93),Z5996,(R u1 Z45 1)⟩,⟨Z496,(R u100 Z2283 100),Z6596,Z496⟩,⟨(R u84 Z920 84),(R Z2782 u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1370,Z3613,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z126 65),(R u100 Z1846 100),Z6164,(R u65 Z126 65)⟩,⟨Z541,(R u112 (R (R Z2484 u80 80) u110 110) 112),(R (R Z6786 u16 16) u80 80),Z541⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z2998 u124 124),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u84 Z1444 84),Z3794,(R u84 Z1444 84),(R u84 Z1444 84)⟩⟩,⟨⟨(R u8 Z261 8),(R u40 (R u39 Z1987 39) 40),(R (R Z6308 u16 16) u80 80),(R u8 Z261 8)⟩,⟨Z569,(R u49 Z2530 49),(R (R Z7173 u16 16) u80 80),Z569⟩,⟨Z1167,(R Z3209 u110 110),Z1167,Z1167⟩,⟨(R u93 Z1499 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩⟩,⟨⟨(R u8 Z354 8),Z2198,Z6496,(R u8 Z354 8)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u113 Z2603 113),(R (R Z7451 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1304 u81 81),Z3458,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u93 Z1536 93),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1564 29),(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R u65 Z24 65)⟩,⟨(R u65 Z434 65),Z2235,Z6520,(R u65 Z434 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R u113 Z2616 113),(R (R Z7477 u16 16) u80 80),(R (R Z719 u80 80) u110 110)⟩,⟨Z1343,Z3489,Z1343,Z1343⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1630 u16 16) u24 24) u64 64),Z6024,(R u65 Z70 65)⟩,⟨Z507,(R u109 Z2323 109),Z6680,Z507⟩,⟨(R (R Z960 u17 17) u20 20),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1408,Z3633,Z1408,Z1408⟩⟩,⟨⟨Z141,(R (R u100 Z1866 100) u104 104),Z6216,Z141⟩,⟨Z550,(R u113 Z2507 113),(R (R Z6935 u16 16) u80 80),Z550⟩,⟨(R u29 Z1044 29),(R (R Z3048 u124 124) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u84 Z1453 84),Z3861,(R u84 Z1453 84),(R u84 Z1453 84)⟩⟩,⟨⟨Z300,Z2150,(R (R Z6332 u16 16) u80 80),Z300⟩,⟨Z580,(R u113 Z2556 113),(R (R Z7296 u16 16) u80 80),Z580⟩,⟨(R u88 Z1181 88),Z3339,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u29 Z1506 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 (R u29 Z1568 29) 63),Z5960,(R u1 Z36 1)⟩,⟨Z459,Z2246,Z6548,Z459⟩,⟨(R (R Z747 u16 16) u47 47),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z747 u16 16) u47 47)⟩,⟨Z1354,Z3505,Z1354,Z1354⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1735 u33 33) u36 36) u38 38),Z6080,(R u1 Z92 1)⟩,⟨Z511,(R u45 Z2336 45),(R (R Z6733 u16 16) u80 80),Z511⟩,⟨(R u88 (R u84 Z1016 84) 88),(R u113 Z2933 113),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1414,Z3649,Z1414,Z1414⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u109 (R u102 Z1905 102) 109),Z6252,(R u100 (R u84 Z183 84) 100)⟩,⟨Z561,(R u113 Z2515 113),Z7064,Z561⟩,⟨Z1113,(R u109 (R u93 Z3150 93) 109),Z1113,Z1113⟩,⟨(R u93 Z1485 93),Z3875,(R u93 Z1485 93),(R u93 Z1485 93)⟩⟩,⟨⟨(R u39 Z320 39),Z2177,Z6416,(R u39 Z320 39)⟩,⟨Z593,(R u49 Z2576 49),(R (R (R Z7306 u16 16) u64 64) u80 80),Z593⟩,⟨(R u88 Z1229 88),Z3359,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u93 Z1527 93),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u93 Z1582 93),Z5980,(R u1 Z42 1)⟩,⟨Z478,(R u112 Z2275 112),Z6580,Z478⟩,⟨(R Z774 u80 80),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1360,Z3581,Z1360,Z1360⟩⟩,⟨⟨(R u65 Z115 65),Z1765,Z6136,(R u65 Z115 65)⟩,⟨Z531,(R u109 Z2421 109),Z6770,Z531⟩,⟨(R u88 (R u84 Z1022 84) 88),(R Z2995 u124 124),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R (R Z1437 u20 20) u60 60),Z3756,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u102 Z1974 102) u104 104) u110 110),Z6284,(R u65 Z232 65)⟩,⟨Z565,(R u49 Z2524 49),(R (R Z7078 u16 16) u80 80),Z565⟩,⟨(R u88 Z1135 88),Z3195,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u93 Z1492 93),Z3884,(R u93 Z1492 93),(R u93 Z1492 93)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z2185 u110 110),Z6436,(R (R Z349 u72 72) u103 103)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u49 Z2589 49),(R (R Z7437 u16 16) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1281 93),Z3451,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u93 Z1533 93),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1606,Z6004,(R u65 Z63 65)⟩,⟨Z497,(R u112 (R u100 Z2286 100) 112),Z6632,Z497⟩,⟨(R u84 Z923 84),Z2787,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1380,Z3614,Z1380,Z1380⟩⟩,⟨⟨(R u65 Z127 65),(R u100 Z1847 100),Z6184,(R u65 Z127 65)⟩,⟨Z543,(R u112 (R (R (R Z2485 u80 80) u104 104) u110 110) 112),(R (R Z6789 u16 16) u80 80),Z543⟩,⟨(R u88 (R u84 Z1032 84) 88),Z2999,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1445,Z3799,Z1445,Z1445⟩⟩,⟨⟨(R u102 Z282 102),(R u39 Z1996 39),(R (R Z6312 u16 16) u80 80),(R u102 Z282 102)⟩,⟨Z573,(R u49 Z2531 49),(R (R Z7191 u16 16) u80 80),Z573⟩,⟨(R Z1172 u24 24),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z2212 u47 47),Z6500,(R u40 (R u8 Z357 8) 40)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u113 Z2604 113),(R (R Z7457 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1307,Z3460,Z1307,Z1307⟩,⟨(R u29 Z1554 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10661 ok10661)
