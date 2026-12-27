import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s16926 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008898681950699560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8389140541) (lf 882782497342423052) (lf 8389140541) (lf 8389140541)) (lf 1648378493627318318) (lf 123151745310766)) (node (node (lf 25840603750411) (lf 117653516058670) (lf 25840603750411) (lf 25840603750411)) (node (lf 59928551661581) (lf 7674728336952530599984) (lf 59928551661581) (lf 59928551661581)) (lf 3195139) (lf 7895909104260166680592)) (node (node (lf 125906229436549) (lf 1117010363385823286) (lf 125906229436549) (lf 125906229436549)) (lf 2040023) (lf 3178809) (lf 9298122862643030704144)) (node (node (lf 129753983254668) (lf 1098955282677071880) (lf 129753983254668) (lf 129753983254668)) (lf 1990819) (lf 756694357259911184) (lf 94561087356958))) (node (node (node (lf 1409392645) (lf 954857684640055340) (lf 1409392645) (lf 1409392645)) (node (lf 1728707) (lf 8707800029585975410702) (lf 1728707) (lf 1728707)) (lf 112434676557187076642734132) (lf 123156241842230)) (node (node (lf 44533509398537) (lf 1135024762163740718) (lf 44533509398537) (lf 44533509398537)) (node (lf 13960298638) (lf 1099005860212703288) (lf 13960298638) (lf 13960298638)) (lf 3375377) (lf 774698303832293392)) (node (node (lf 26940786663461) (lf 963886874261880896) (lf 26940786663461) (lf 26940786663461)) (lf 1007711) (lf 3375437) (lf 6641602571436743295004)) (node (node (lf 26941055115281) (lf 90163711868936) (lf 26941055115281) (lf 26941055115281)) (lf 15906676901) (lf 1116971880478695440) (lf 4295409694))) (node (node (node (lf 13355835527) (lf 963864884029161516) (lf 13355835527) (lf 13355835527)) (node (lf 15503909063) (lf 1062963868517138454) (lf 15503909063) (lf 15503909063)) (lf 9298276040562678857908) (lf 136350381572160)) (node (node (lf 10256777044238822162438) (lf 9150485879449511854132) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15101206733) (lf 9003056057440805912656) (lf 15101206733) (lf 15101206733)) (lf 3522845) (lf 7896017190651223769104)) (node (node (lf 31339370061833) (lf 8265105225299742343240) (lf 31339370061833) (lf 31339370061833)) (lf 8389369933) (lf 3539291) (lf 85766202376220)) (node (node (lf 93091568025198314593337364) (lf 108856349229064) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 57731139051561) (lf 10939269150) (lf 963882476215304222))) (node (node (node (lf 42334217805837) (lf 9150593961442522431532) (lf 42334217805837) (lf 42334217805837)) (node (lf 13490512069) (lf 8707800041680603316260) (lf 13490512069) (lf 13490512069)) (lf 1024123) (lf 1008923975214694486)) (node (node (lf 1843345) (lf 112155286831158) (lf 1843345) (lf 1843345)) (lf 134704470319301) (lf 3375405) (lf 1134986279256588304)) (node (node (lf 24741897609229) (lf 9298122900026426048596) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457348688) (lf 3309941) (lf 7896125283639350624284)) (node (node (lf 66524279136309) (lf 1098992666072973320) (lf 66524279136309) (lf 66524279136309)) (lf 15839617226) (lf 963862690173468712) (lf 810740295393460264)))) (node (node (node (node (lf 1138823) (lf 8265060171711282511912) (lf 1138823) (lf 1138823)) (node (lf 4094009373) (lf 7674728317161321299980) (lf 4094009373) (lf 4094009373)) (lf 15839592656) (lf 138549404860462)) (node (node (lf 9731956871) (lf 918844280247222318) (lf 9731956871) (lf 9731956871)) (node (lf 100344827939107644646129676) (lf 9002947953457562779696) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3293443) (lf 79167924453392)) (node (node (lf 8412526037914533249156) (lf 1135043453861691446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1745097) (lf 3506491) (lf 774704900767727644)) (node (node (lf 61026049777679) (lf 78069083783176) (lf 61026049777679) (lf 61026049777679)) (lf 7047258149) (lf 810727101253836816) (lf 1008900880973791262))) (node (node (node (lf 13221601413) (lf 810742495222071340) (lf 13221601413) (lf 13221601413)) (node (lf 117111747322053) (lf 1062963868517138452) (lf 117111747322053) (lf 117111747322053)) (lf 139104933028053) (lf 138549404860470)) (node (node (lf 97316511015053) (lf 98960341909556) (lf 97316511015053) (lf 97316511015053)) (node (lf 53331750395977) (lf 9002902928456405270596) (lf 53331750395977) (lf 53331750395977)) (lf 3490065) (lf 7822194185559232315408)) (node (node (lf 31339370061863) (lf 1008923970718318656) (lf 31339370061863) (lf 31339370061863)) (lf 104576584825608356753915930) (lf 3391829) (lf 7822194192156302082076)) (node (node (lf 11879686313) (lf 1098968476816801800) (lf 11879686313) (lf 11879686313)) (lf 7449944167) (lf 756694358065217564) (lf 138546787041310))) (node (node (node (lf 79791760605864921497911300) (lf 7527172396562072010796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1646665) (lf 8560036937906308562980) (lf 1646665) (lf 1646665)) (lf 1990871) (lf 954873077803057219)) (node (node (lf 10478020865789331144716) (lf 9298077846437966217268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 16309199059) (lf 3473695) (lf 79169132609552)) (node (node (lf 89462576903014139050622984) (lf 9298276015816687157320) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15101305037) (lf 3473761) (lf 1134992876326273052)) (node (node (lf 16376045732) (lf 134148203675656) (lf 16376045732) (lf 16376045732)) (lf 16712016103) (lf 123156241842206) (lf 1008922871206674462))) (node (node (node (lf 112709673787525) (lf 1008905279020367918) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044949476249747652) (lf 792724797640802342) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 8389566525) (lf 1135024764781297750)) (node (node (lf 352291) (lf 136347495432246) (lf 352291) (lf 352291)) (lf 12617996332616565440534) (lf 3359023) (lf 9298059812248247402512)) (node (node (lf 90673421238059478307651620) (lf 9150593984532266614870) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 827459) (lf 3219847) (lf 8265096193911231774748)) (node (node (lf 35737953542185) (lf 1099008059235991560) (lf 35737953542185) (lf 35737953542185)) (lf 15906726093) (lf 1134999476013858856) (lf 1008898681950552104)))) (node (node (node (node (lf 1335435) (lf 8265105207707556298792) (lf 1335435) (lf 1335435)) (node (lf 1441187618913452080) (lf 747675606019391502) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 13651140117478999998514) (lf 963869282075697204)) (node (node (lf 26939175854093) (lf 1008918473160097838) (lf 26939175854093) (lf 26939175854093)) (node (lf 130305886822541) (lf 1062957271447273528) (lf 130305886822541) (lf 130305886822541)) (lf 3514795) (lf 918813493921300496)) (node (node (lf 88858040197222780681601030) (lf 1008916274136809536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 2040009) (lf 3506497) (lf 1008892084880654364)) (node (node (lf 1450033) (lf 129749619998728) (lf 1450033) (lf 1450033)) (lf 7852564549) (lf 900799095143686160) (lf 123151745138718))) (node (node (node (lf 1543577607) (lf 94562295398444) (lf 1543577607) (lf 1543577607)) (node (lf 8412634141899923931268) (lf 7382433814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 139104664461525) (lf 109964249595968)) (node (node (lf 936845489248256140) (lf 900818886352961588) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 15101206733) (lf 8707908145663846449220) (lf 15101206733) (lf 15101206733)) (lf 3293461) (lf 79169132544016)) (node (node (lf 57728185999399) (lf 1135030259721961536) (lf 57728185999399) (lf 57728185999399)) (lf 1810525) (lf 3359063) (lf 9297933718055750565916)) (node (node (lf 3691421747) (lf 1062940778772611080) (lf 3691421747) (lf 3691421747)) (lf 6912794663) (lf 900805692213452828) (lf 117653516058654))) (node (node (node (lf 13624254603) (lf 7896125292435443646508) (lf 13624254603) (lf 13624254603)) (node (lf 57729796874311) (lf 8560081973902582349860) (lf 57729796874311) (lf 57729796874311)) (lf 8121131113) (lf 954875276826345539)) (node (node (lf 14765236364) (lf 9298113875234985246772) (lf 14765236364) (lf 14765236364)) (lf 8929188018558074372242) (lf 3195173) (lf 1008885487811084304)) (node (node (lf 96768366002340) (lf 8265105227498765598796) (lf 96768366002340) (lf 96768366002340)) (lf 14832803997) (lf 3228003) (lf 963856087936139292)) (node (node (lf 31339772698647) (lf 1062957271447273480) (lf 31339772698647) (lf 31339772698647)) (lf 15638241481) (lf 138549404860446) (lf 1117010363385823262))) (node (node (node (lf 112711552966797) (lf 109955995058222) (lf 112711552966797) (lf 112711552966797)) (node (lf 1925323) (lf 8707745999584586399782) (lf 1925323) (lf 1925323)) (lf 16980541660) (lf 1117015865977405536)) (node (node (lf 1351717) (lf 1008916274136809526) (lf 1351717) (lf 1351717)) (lf 12617996332616565440534) (lf 3375413) (lf 9150503874056812068880)) (node (node (lf 90673421238059478307602444) (lf 76974068793356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1925349) (lf 3473789) (lf 9150548916650155622428)) (node (node (lf 11511308765289750364200) (lf 9002650696090946486284) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 15906676909) (lf 900814488306475052) (lf 8264952085320225423400)))) (node (node (node (node (lf 872488965) (lf 9298275998224501112872) (lf 872488965) (lf 872488965)) (node (lf 680003) (lf 792711603501269006) (lf 680003) (lf 680003)) (lf 68727597867093) (lf 10939269174)) (node (node (lf 44533509398543) (lf 1117009263874179118) (lf 44533509398543) (lf 44533509398543)) (node (lf 8707854109071898132620) (lf 1098987168514752568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3293449) (lf 6346436645261274316816)) (node (node (lf 126455112851618) (lf 963882476215304256) (lf 126455112851618) (lf 126455112851618)) (lf 761931) (lf 3260741) (lf 8264898035527627112476)) (node (node (lf 35737416622121) (lf 114354578178056) (lf 35737416622121) (lf 35737416622121)) (lf 15638241477) (lf 1008885487810928656) (lf 954862082686615582))) (node (node (node (lf 2617368583) (lf 1135001672419295276) (lf 2617368583) (lf 2617368583)) (node (lf 12027664485213765386246) (lf 1062957271447273494) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9298276040563618513076) (lf 123151745286179)) (node (node (lf 10182836931262867980292) (lf 1008905279020466228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1843409) (lf 9002947965552190685254) (lf 1843409) (lf 1843409)) (lf 3391773) (lf 1116971880478523408)) (node (node (lf 57727649128485) (lf 9150503904843137646664) (lf 57727649128485) (lf 57727649128485)) (lf 6510321693) (lf 3539287) (lf 1116978477548290076)) (node (node (lf 64325255864341) (lf 936845484885409800) (lf 64325255864341) (lf 64325255864341)) (lf 1892551) (lf 1116978477548462108) (lf 1008916274136809502))) (node (node (node (lf 24740957921293) (lf 9150539918246993887276) (lf 24740957921293) (lf 24740957921293)) (node (lf 44535120437257) (lf 1098968476816965668) (lf 44535120437257) (lf 44535120437257)) (lf 16712114409) (lf 1135019264605519939)) (node (node (lf 10551960965571011592206) (lf 9150593965840568942644) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12544200348022960848916) (lf 3260711) (lf 954842291477413904)) (node (node (lf 127555161366692) (lf 9298167931624653324364) (lf 127555161366692) (lf 127555161366692)) (lf 6510338135) (lf 3285391) (lf 7822320292945868685340)) (node (node (lf 1396146674501828630) (lf 1062958370958917640) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 15638012073) (lf 810740302842593320) (lf 1135043453861691422))) (node (node (node (lf 7527046286980976582794) (lf 138546787041326) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59928551710733) (lf 936845484885475376) (lf 59928551710733) (lf 59928551710733)) (lf 8389599297) (lf 1135043453861691459)) (node (node (lf 99517145063557) (lf 1117004865827602486) (lf 99517145063557) (lf 99517145063557)) (lf 15101255893) (lf 3359031) (lf 9150539902853831098384)) (node (node (lf 96768634421388) (lf 792710503452475400) (lf 96768634421388) (lf 96768634421388)) (lf 1990887) (lf 3211649) (lf 9298275991627431346204)) (node (node (lf 11585104750432842235930) (lf 9002749775282748817420) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 139104127590573) (lf 1116987273641484332) (lf 1008898681950617640))))) (node (node (node (node (node (lf 1106053) (lf 1116985074618204200) (lf 1106053) (lf 1106053)) (node (lf 4094074925) (lf 936825693676175372) (lf 4094074925) (lf 4094074925)) (lf 15906709681) (lf 123158389325870)) (node (node (lf 25840603750407) (lf 123151745286190) (lf 25840603750407) (lf 25840603750407)) (node (lf 100344237589254090412032012) (lf 8707746005082144538672) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3219847) (lf 8264843985735028801552)) (node (node (lf 6641602578041397330052) (lf 1135024762163740726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15101239497) (lf 3359035) (lf 9150593946049359642640)) (node (node (lf 26941189349415) (lf 738668406630367240) (lf 26941189349415) (lf 26941189349415)) (lf 8929278100447367282850) (lf 774708755769425936) (lf 94562295316510))) (node (node (node (lf 2483200005) (lf 963864884029014060) (lf 2483200005) (lf 2483200005)) (node (lf 1613893) (lf 9002947934765865107470) (lf 1613893) (lf 1613893)) (lf 139104664576213) (lf 123151745310774)) (node (node (lf 10035244958226898321416) (lf 1117015860944044078) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 13960265870) (lf 7674737355146901635140) (lf 13960265870) (lf 13960265870)) (lf 3408145) (lf 774698305040252944)) (node (node (lf 31338833174565) (lf 1008922871206674496) (lf 31338833174565) (lf 31338833174565)) (lf 680011) (lf 3391821) (lf 774704901438930972)) (node (node (lf 35737416605713) (lf 936838887815544840) (lf 35737416605713) (lf 35737416605713)) (lf 16443547845) (lf 1134996725959720976) (lf 109955995058206))) (node (node (node (lf 13356032135) (lf 1008900880973955116) (lf 13356032135) (lf 13356032135)) (node (lf 14430036103) (lf 6494001601647080685604) (lf 14430036103) (lf 14430036103)) (lf 2040051) (lf 136347495456832)) (node (node (lf 237595) (lf 9298059832039456702516) (lf 237595) (lf 237595)) (lf 14027432081) (lf 3359007) (lf 8264952072126085890064)) (node (node (lf 57728186064937) (lf 9150548940839411433544) (lf 57728186064937) (lf 57728186064937)) (lf 6241755165) (lf 3318163) (lf 900805692213346332)) (node (node (lf 1482916) (lf 114354578456584) (lf 1482916) (lf 1482916)) (lf 13282128667113555558440) (lf 4496818206) (lf 1008918473160097822))) (node (node (node (lf 81000833945388945089052676) (lf 9298167914032467279916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128106595147973) (lf 936838889829171236) (lf 128106595147973) (lf 128106595147973)) (lf 1007731) (lf 1008923970718318659)) (node (node (lf 15033663632) (lf 116553870213174) (lf 15033663632) (lf 15033663632)) (lf 16443416773) (lf 3391789) (lf 7527172381168909221904)) (node (node (lf 59926672416781) (lf 9150593983432754987092) (lf 59926672416781) (lf 59926672416781)) (lf 1843421) (lf 3252619) (lf 8265060165114212745244)) (node (node (lf 35737953558569) (lf 1062977062656868360) (lf 35737953558569) (lf 35737953558569)) (lf 1941613) (lf 1008898686447255592) (lf 92363272077352)))) (node (node (node (node (lf 1204359) (lf 8265096200508301541416) (lf 1204359) (lf 1204359)) (node (lf 8389107757) (lf 8707745985290935238668) (lf 8389107757) (lf 8389107757)) (lf 15839592624) (lf 98966985687092)) (node (node (lf 79174434898054) (lf 1008916274136809518) (lf 79174434898054) (lf 79174434898054)) (node (lf 100344827939109294114897932) (lf 891820483057057848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3318163) (lf 810727101253795856)) (node (node (lf 8412526040113556504708) (lf 918844280247222336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 2040021) (lf 3350935) (lf 85766202179612)) (node (node (lf 11142049619144025096206) (lf 936826793187459080) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 7852630117) (lf 89619861782544) (lf 1116987273641295902))) (node (node (node (lf 13221798021) (lf 8264952087519248678956) (lf 13221798021) (lf 13221798021)) (node (lf 117111747289221) (lf 936838887815544854) (lf 117111747289221) (lf 117111747289221)) (lf 139104933028021) (lf 138546787147830)) (node (node (lf 11879456911) (lf 1008905279020384308) (lf 11879456911) (lf 11879456911)) (node (lf 44535388905489) (lf 8560226106682844512324) (lf 44535388905489) (lf 44535388905489)) (lf 3178773) (lf 7895981161854204739600)) (node (node (lf 26940786663433) (lf 1117010363385823296) (lf 26940786663433) (lf 26940786663433)) (lf 1810635) (lf 3424597) (lf 7895981168451274506268)) (node (node (lf 11879686289) (lf 792724797103849480) (lf 11879686289) (lf 11879686289)) (lf 7047274567) (lf 774704902311346204) (lf 109955995140126))) (node (node (node (lf 9740205152082650513412) (lf 7896107278036934131756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 44535120453701) (lf 8707610890496253411364) (lf 44535120453701) (lf 44535120453701)) (lf 1892567) (lf 1008916274136809507)) (node (node (lf 10478164998020038606868) (lf 7896161325630509187124) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 14295916691) (lf 3490079) (lf 900799095143579664)) (node (node (lf 89464347790445215167578120) (lf 8265096220299510841420) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 16980386013) (lf 3490145) (lf 900805692213428252)) (node (node (lf 16376045732) (lf 891820483057057800) (lf 16376045732) (lf 16376045732)) (lf 15638257865) (lf 123151745310750) (lf 1117009263874179102))) (node (node (node (lf 95118293082253) (lf 1116991671687872558) (lf 95118293082253) (lf 95118293082253)) (node (lf 1663051) (lf 8560081975002093977638) (lf 1663051) (lf 1663051)) (lf 114852565098911132447113276) (lf 1135024762163740739)) (node (node (lf 417827) (lf 138546787123254) (lf 417827) (lf 417827)) (lf 1540282755446358038) (lf 3440943) (lf 7822338300747308433424)) (node (node (lf 90673421184014633310388236) (lf 9298167937122211463254) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 843843) (lf 3375485) (lf 9150539909450900865052)) (node (node (lf 66524816023605) (lf 6493893502061884063756) (lf 66524816023605) (lf 66524816023605)) (lf 15906726061) (lf 94568939110444) (lf 810740295527727144)))) (node (node (node (node (lf 1597579) (lf 9298122875837170237480) (lf 1597579) (lf 1597579)) (node (lf 565315) (lf 6125057700878335901710) (lf 565315) (lf 565315)) (lf 2007283) (lf 1008905279020367907)) (node (node (lf 44531361898509) (lf 1117004865827602478) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707854109071898132676) (lf 1098986069003108408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3547567) (lf 1008885487810887696)) (node (node (lf 88859811084653856798556166) (lf 1117002666804314176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1117015867253227720) (lf 3522881) (lf 1116978477548159004)) (node (node (lf 26941189365801) (lf 3758276616) (lf 26941189365801) (lf 26941189365801)) (lf 7852564517) (lf 954842291477176336) (lf 136347495284766))) (node (node (node (lf 2617319431) (lf 918828887084285996) (lf 2617319431) (lf 2617319431)) (node (lf 8412670170696942895236) (lf 134148203675670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104664461493) (lf 112155286855744)) (node (node (lf 1543675923) (lf 918833285130879028) (lf 1543675923) (lf 1543675923)) (node (lf 1712333) (lf 1062957271581818948) (lf 1712333) (lf 1712333)) (lf 3162391) (lf 900799095143514128)) (node (node (lf 57727112241161) (lf 1135043453861691456) (lf 57727112241161) (lf 57727112241161)) (lf 6510321749) (lf 3408215) (lf 85766202310684)) (node (node (lf 3691405331) (lf 96760781733896) (lf 3691405331) (lf 3691405331)) (lf 1908967) (lf 954848888547205148) (lf 123151745286174))) (node (node (node (lf 13624270987) (lf 8265060173910305767468) (lf 13624270987) (lf 13624270987)) (node (lf 44535120453641) (lf 936838887815708708) (lf 44535120453641) (lf 44535120453641)) (lf 8121131065) (lf 963882476215304259)) (node (node (lf 1288046537603203086) (lf 8265105214304626065460) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1744981) (lf 3309861) (lf 1116971880478588944)) (node (node (lf 1044931881915957412) (lf 9150548943038434689100) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 16980353229) (lf 3178857) (lf 1008892084880932892)) (node (node (lf 30239992635415) (lf 1098986069003108360) (lf 30239992635415) (lf 30239992635415)) (lf 15638241449) (lf 138546787147806) (lf 1135024762163740702))) (node (node (node (lf 6346382602072256233604) (lf 116553870131246) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1663115) (lf 8707800042780114944038) (lf 1663115) (lf 1663115)) (lf 16980476124) (lf 1135030262339436640)) (node (node (lf 29140078370853) (lf 1117002666804314166) (lf 29140078370853) (lf 29140078370853)) (lf 14430134471) (lf 3391797) (lf 9298077826646756917264)) (node (node (lf 97318390243469) (lf 90163711868955) (lf 97318390243469) (lf 97318390243469)) (lf 1990885) (lf 3506557) (lf 9298122869240100470812)) (node (node (lf 499763) (lf 936825693675880460) (lf 499763) (lf 499763)) (lf 16980484301) (lf 1008900885470511148) (lf 9150395800859894513704)))) (node (node (node (node (lf 1409359877) (lf 94562295332908) (lf 1409359877) (lf 1409359877)) (node (lf 1614019) (lf 7674638246268285353998) (lf 1614019) (lf 1614019)) (lf 68727597867061) (lf 4496818230)) (node (node (lf 26939175837705) (lf 1135023662652096558) (lf 26939175837705) (lf 26939175837705)) (node (lf 8707854109071898083468) (lf 1044949469739221048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326217) (lf 756683905322778640)) (node (node (lf 1035920284480454790) (lf 1008918473160097856) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1007709) (lf 3162439) (lf 9150341751067296202780)) (node (node (lf 26941189333009) (lf 127550328324104) (lf 26941189333009) (lf 26941189333009)) (lf 15638241445) (lf 1008895936393117712) (lf 1008905279020367902))) (node (node (node (lf 2617434119) (lf 900814488306450476) (lf 2617434119) (lf 2617434119)) (node (lf 12027736542807803314182) (lf 936857579513495574) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9298276040563618382004) (lf 123156241842240)) (node (node (lf 10182981059645083369476) (lf 1116991671687970868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15101206673) (lf 8707908146763358076998) (lf 15101206673) (lf 15101206673)) (lf 3440925) (lf 810727101388193808)) (node (node (lf 31338833158153) (lf 9298077857433082495048) (lf 31338833158153) (lf 31338833158153)) (lf 6241820749) (lf 3359067) (lf 810733699129049116)) (node (node (lf 64324987297813) (lf 1044931877552914440) (lf 64324987297813) (lf 64324987297813)) (lf 1892519) (lf 1134992876326379548) (lf 1117002666804314142))) (node (node (node (lf 42333143965709) (lf 8265105209906579554348) (lf 42333143965709) (lf 42333143965709)) (node (lf 57729259970569) (lf 7674728330355460833316) (lf 57729259970569) (lf 57729259970569)) (lf 2040053) (lf 963886874261880899)) (node (node (lf 1286289) (lf 9298167918430513791028) (lf 1286289) (lf 1286289)) (lf 12544308438262509879316) (lf 3309863) (lf 963849490866372624)) (node (node (lf 3154485291) (lf 9298276018015710412876) (lf 3154485291) (lf 3154485291)) (lf 6510338079) (lf 3342703) (lf 7896107269240841109532)) (node (node (lf 1396146674501730326) (lf 1098987168514752520) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 9150634525732254580904) (lf 92369915920424) (lf 774711497971826728))) (node (node (node (lf 7527046286980976582788) (lf 109955995140142) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 59928820162629) (lf 1044931877552980016) (lf 59928820162629) (lf 59928820162629)) (lf 8389402689) (lf 6346382602065745772560)) (node (node (lf 125906229469349) (lf 1135019264605519926) (lf 125906229469349) (lf 125906229469349)) (lf 1761493) (lf 3408183) (lf 9298113855443775946768)) (node (node (lf 129754184655012) (lf 76969572139016) (lf 129754184655012) (lf 129754184655012)) (lf 1892515) (lf 734172510832263184) (lf 92363272028190)) (node (node (lf 4362575925) (lf 792710503989641228) (lf 4362575925) (lf 4362575925)) (lf 139104127393965) (lf 10939269166) (lf 900812289283194920))))) (node (node (node (node (node (lf 1138821) (lf 1134999473396121640) (lf 1138821) (lf 1138821)) (node (lf 4094074909) (lf 1044912086343680012) (lf 4094074909) (lf 4094074909)) (lf 15906513073) (lf 136350381572142)) (node (node (lf 9961448974183116652550) (lf 136347495432238) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 100344827885064449117683724) (lf 9002893910262034235440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 3227907) (lf 9150287701274697891856)) (node (node (lf 8412526040113757855906) (lf 1117015860944044086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1843413) (lf 3391803) (lf 9298167898639304491024)) (node (node (lf 61026184060967) (lf 747675606019325960) (lf 61026184060967) (lf 61026184060967)) (lf 1876069) (lf 774698305241579536) (lf 918828887084204062))) (node (node (node (lf 4630683653) (lf 1008900880973807660) (lf 4630683653) (lf 4630683653)) (node (lf 46734412161093) (lf 936838887815544852) (lf 46734412161093) (lf 46734412161093)) (lf 139104664576181) (lf 123158389325878)) (node (node (lf 10035389090457605750796) (lf 1135030259721961518) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 13557612686) (lf 8560181070686570725444) (lf 13557612686) (lf 13557612686)) (lf 3440913) (lf 7379472327789397770256)) (node (node (lf 22542605918217) (lf 1117009263874179136) (lf 22542605918217) (lf 22542605918217)) (lf 1007699) (lf 3440973) (lf 774704902110019612)) (node (node (lf 35737416572945) (lf 1044925280483049480) (lf 35737416572945) (lf 35737416572945)) (lf 16443547813) (lf 1134986279256612880) (lf 123151745204254))) (node (node (node (lf 40134926016521) (lf 1116987273641459756) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503777927) (lf 747687701855387684) (lf 15503777927) (lf 15503777927)) (lf 2040039) (lf 138549404860480)) (node (node (lf 253979) (lf 8265060178308352278580) (lf 253979) (lf 253979)) (lf 14027399313) (lf 3408159) (lf 9150395787665754980368)) (node (node (lf 57727649128457) (lf 9150593976835685220424) (lf 57727649128457) (lf 57727649128457)) (lf 8389369885) (lf 3375457) (lf 1008892084880850972)) (node (node (lf 16376045732) (lf 127550328602632) (lf 16376045732) (lf 16376045732)) (lf 108807751456828358694338600) (lf 112155286855710) (lf 1117004865827602462))) (node (node (node (lf 81000834017446539126980612) (lf 9298276000423524368428) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15638012103) (lf 9002947946860493013028) (lf 15638012103) (lf 15638012103)) (lf 2072701) (lf 1008923977362178134)) (node (node (lf 303139) (lf 117653516058678) (lf 303139) (lf 303139)) (lf 1761367) (lf 3457325) (lf 8265042144118633463824)) (node (node (lf 59926403915789) (lf 9298167936022699835476) (lf 59926403915789) (lf 59926403915789)) (lf 1843409) (lf 3449251) (lf 9150503880653881835548)) (node (node (lf 66524816023607) (lf 1099005860212703240) (lf 66524816023607) (lf 66524816023607)) (lf 68726792233005) (lf 1008913530189774888) (lf 954855485616799784)))) (node (node (node (node (lf 1335431) (lf 9150539916047970631720) (lf 1335431) (lf 1335431)) (node (lf 8389107741) (lf 8707800028486463782924) (lf 8389107741) (lf 8389107741)) (lf 15839396016) (lf 98960543236148)) (node (node (lf 1187857) (lf 1117002666804314158) (lf 1187857) (lf 1187857)) (node (lf 114912724082829) (lf 936856480001851448) (lf 114912724082829) (lf 114912724082829)) (lf 3449251) (lf 79169132412944)) (node (node (lf 1368103) (lf 954873077803057216) (lf 1368103) (lf 1368103)) (lf 1843401) (lf 3375425) (lf 900805692213149724)) (node (node (lf 11142328842871013457958) (lf 1062927584632881160) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 7315693637) (lf 89619861864464) (lf 1135001672419213342))) (node (node (node (lf 1105927) (lf 9150395803058917769260) (lf 1105927) (lf 1105927)) (node (lf 8412670172896167502018) (lf 91263223513110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136905641205941) (lf 109962102112320)) (node (node (lf 11879456909) (lf 1116991671687888948) (lf 11879456909) (lf 11879456909)) (node (lf 53331750395921) (lf 8707800059272789360708) (lf 53331750395921) (lf 53331750395921)) (lf 3195157) (lf 8264916043329066860560)) (node (node (lf 57727649128487) (lf 1135024762163740736) (lf 57727649128487) (lf 57727649128487)) (lf 1728715) (lf 3490133) (lf 8264916049926136627228)) (node (node (lf 11879653521) (lf 91263223513096) (lf 11879653521) (lf 11879653521)) (lf 7047274535) (lf 85766403702812) (lf 112155286831134))) (node (node (node (lf 1006739467) (lf 8265042159511796252716) (lf 1006739467) (lf 1006739467)) (node (lf 57729259987013) (lf 792723698129174564) (lf 57729259987013) (lf 57729259987013)) (lf 136355684073686) (lf 1117002666804314179)) (node (node (lf 10478164998020038606860) (lf 8265096207105371308084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 14430134419) (lf 3522847) (lf 918813493921497104)) (node (node (lf 128104984289447) (lf 9150539935839179931724) (lf 128104984289447) (lf 128104984289447)) (lf 14832804045) (lf 3514795) (lf 918820090991345692)) (node (node (lf 31339772796967) (lf 936856480001851400) (lf 31339772796967) (lf 31339772796967)) (lf 15638257833) (lf 123158389325854) (lf 1135023662652096542))) (node (node (node (lf 112711552868493) (lf 1135006070465789998) (lf 112711552868493) (lf 112711552868493)) (node (lf 1679563) (lf 1044926379994841126) (lf 1679563) (lf 1679563)) (lf 139104597410012) (lf 1117015863829921888)) (node (node (lf 1351843) (lf 918844280247222326) (lf 1351843) (lf 1351843)) (lf 1540278906820018198) (lf 3457327) (lf 7896125277042280857616)) (node (node (lf 90673421238059478307651596) (lf 9298276023513268551766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 106994141370981130044981282) (lf 3391869) (lf 9298113862040845713436)) (node (node (lf 66524279119913) (lf 639588116658765836) (lf 66524279119913) (lf 66524279119913)) (lf 16980484325) (lf 94568939257900) (lf 810740296198815784)))) (node (node (node (node (lf 1335443) (lf 9150593959243499175976) (lf 1335443) (lf 1335443)) (node (lf 581699) (lf 7674584203072756809742) (lf 581699) (lf 581699)) (lf 1990867) (lf 1008905283517022260)) (node (node (lf 26939175854089) (lf 1135019264605519918) (lf 26939175854089) (lf 26939175854089)) (node (lf 8117504253868195217548) (lf 936857579513495608) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3178761) (lf 1116971880478392336)) (node (node (lf 88859811120682653817520134) (lf 1135017065582231616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 778333) (lf 3547567) (lf 1134992876326076444)) (node (node (lf 35737416622125) (lf 107756703105032) (lf 35737416622125) (lf 35737416622125)) (lf 15906709733) (lf 954842291477438480) (lf 138546786975774))) (node (node (node (lf 4764803079) (lf 1008900880973873196) (lf 4764803079) (lf 4764803079)) (node (lf 8412670172895966150788) (lf 891820483057057814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104664330421) (lf 116553870237760)) (node (node (lf 1720467) (lf 954862082686713908) (lf 1720467) (lf 1720467)) (node (lf 14027432081) (lf 8560226107782356140102) (lf 14027432081) (lf 14027432081)) (lf 3277079) (lf 963849490866225168)) (node (node (lf 31339370061861) (lf 7822338331533634011208) (lf 31339370061861) (lf 31339370061861)) (lf 6510321741) (lf 3424599) (lf 963856087935991836)) (node (node (lf 1482805) (lf 882802288551657480) (lf 1482805) (lf 1482805)) (lf 15638257863) (lf 963856087936163868) (lf 136347495432222))) (node (node (node (lf 1155085) (lf 9150503889449974857772) (lf 1155085) (lf 1155085)) (node (lf 57729259986953) (lf 1044925280483213348) (lf 57729259986953) (lf 57729259986953)) (lf 66528306077753) (lf 1008918473160097859)) (node (node (lf 1288081172555055126) (lf 9150548929844295155764) (lf 1288081172555055126) (lf 1288081172555055126)) (lf 64327135043605) (lf 3162407) (lf 1134986279256506384)) (node (node (lf 127554691580068) (lf 9298122895628379537484) (lf 127554691580068) (lf 127554691580068)) (lf 14832738461) (lf 3342697) (lf 1116978477548437532)) (node (node (lf 11437233557518980268054) (lf 936857579513495560) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16712016073) (lf 774711505823563816) (lf 1117015860944044062))) (node (node (node (lf 7526974222789667537028) (lf 123151745204270) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1679437) (lf 9002947947960004640806) (lf 1679437) (lf 1679437)) (lf 139104597410012) (lf 1135030259721961539)) (node (node (lf 88255274414891845003001860) (lf 1135017065582231606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1761479) (lf 3424565) (lf 7896161305839299887120)) (node (node (lf 130304007577765) (lf 90168208326692) (lf 130304007577765) (lf 130304007577765)) (lf 1876131) (lf 3539325) (lf 9150593952646429409308)) (node (node (lf 499755) (lf 738667308461096972) (lf 499755) (lf 499755)) (lf 16980484269) (lf 1008900880973979692) (lf 9297969753449839362088)))) (node (node (node (node (lf 2483101701) (lf 900814488306303020) (lf 2483101701) (lf 2483101701)) (node (lf 1630403) (lf 936826793187803150) (lf 1630403) (lf 1630403)) (lf 66528305913909) (lf 112155286855734)) (node (node (lf 44531361882121) (lf 1008923970718318638) (lf 44531361882121) (lf 44531361882121)) (node (lf 13624729743) (lf 1062963868517138488) (lf 13624729743) (lf 13624729743)) (lf 3195149) (lf 756683906530738192)) (node (node (lf 126455045701766) (lf 1117004865827602496) (lf 126455045701766) (lf 126455045701766)) (lf 778323) (lf 3342663) (lf 9297915703657241051164)) (node (node (lf 35737416622097) (lf 747687700647411720) (lf 35737416622097) (lf 35737416622097)) (lf 16443613413) (lf 1008885487811190800) (lf 1116991671687872542))) (node (node (node (lf 4765048839) (lf 918828887084367916) (lf 4765048839) (lf 4765048839)) (node (lf 98531217821732469624815622) (lf 1044943972181000214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150688575524852891828) (lf 123151745310784)) (node (node (lf 47832447049751) (lf 1135006070465888308) (lf 47832447049751) (lf 47832447049751)) (node (lf 1712273) (lf 9003056051943247773766) (lf 1712273) (lf 1712273)) (lf 3473693) (lf 810727102059282448)) (node (node (lf 57728185999397) (lf 8265096218100487585864) (lf 57728185999397) (lf 57728185999397)) (lf 8389369941) (lf 3391835) (lf 8264952078723155656732)) (node (node (lf 93089501971846011145191444) (lf 1098975073886666760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15503777959) (lf 92369915805726) (lf 1135017065582231582))) (node (node (node (lf 42334217707533) (lf 9150548925446248644652) (lf 42334217707533) (lf 42334217707533)) (node (lf 57729796874249) (lf 7674737337554715590692) (lf 57729796874249) (lf 57729796874249)) (lf 2040041) (lf 1008922871206674499)) (node (node (lf 1843357) (lf 9298276004821570879540) (lf 1843357) (lf 1843357)) (lf 102762974726246480931749908) (lf 3326247) (lf 1008885487811166224)) (node (node (lf 7181033515) (lf 8265105231896812109908) (lf 7181033515) (lf 7181033515)) (lf 6376054815) (lf 3482023) (lf 8265042150715703230492)) (node (node (lf 35737953558581) (lf 1044949469739221000) (lf 35737953558581) (lf 35737953558581)) (lf 7449976939) (lf 92369916002344) (lf 774711499179786280))) (node (node (node (lf 1171471) (lf 112155286831150) (lf 1171471) (lf 1171471)) (node (lf 44535388872717) (lf 1098975073886732336) (lf 44535388872717) (lf 44535388872717)) (lf 8120967233) (lf 702640711002193936)) (node (node (lf 99517413499013) (lf 1008922871206674486) (lf 99517413499013) (lf 99517413499013)) (lf 1843415) (lf 3424567) (lf 8265105194513416765456)) (node (node (lf 1062946280693858444) (lf 936825693675814920) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1990891) (lf 702640711203520528) (lf 1008898681950502942)) (node (node (lf 4362575917) (lf 7674638245168773726220) (lf 4362575917) (lf 4362575917)) (lf 9298226494919463764140) (lf 4496818222) (lf 954855485616947240))))) (node (node (node (node (node (lf 1335429) (lf 8265042157312772997160) (lf 1335429) (lf 1335429)) (node (lf 8389107765) (lf 1098955282677432332) (lf 8389107765) (lf 8389107765)) (lf 15638077617) (lf 136347495456814)) (node (node (lf 9731956875) (lf 138546787123246) (lf 9731956875) (lf 9731956875)) (node (lf 100344827939109294114947084) (lf 7674737344151785357360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 3260675) (lf 774698303697960976)) (node (node (lf 8412490009117514285188) (lf 1135030259721961526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16711852233) (lf 3440955) (lf 9298275985030361579536)) (node (node (lf 61026049810471) (lf 792711602964119560) (lf 61026049810471) (lf 61026049810471)) (lf 7047258181) (lf 79169333870608) (lf 963864884028997662))) (node (node (node (lf 11074117765) (lf 1116987273641312300) (lf 11074117765) (lf 11074117765)) (node (lf 97926681115941660810297348) (lf 1062957271447273492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104933028069) (lf 136347495456822)) (node (node (lf 10035389090457605750792) (lf 1135043453861691438) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1712209) (lf 8707755023276515573828) (lf 1712209) (lf 1712209)) (lf 3457297) (lf 7527046280379342618640)) (node (node (lf 57727112241189) (lf 1135023662652096576) (lf 57727112241189) (lf 57727112241189)) (lf 679963) (lf 3457357) (lf 7527046286976412385308)) (node (node (lf 97318390276241) (lf 1062939679260966920) (lf 97318390276241) (lf 97318390276241)) (lf 15369543845) (lf 85766403506204) (lf 136347495350302))) (node (node (node (lf 9740061023700435124228) (lf 1135001672419377196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486466154191170060422) (lf 7674593222366639472676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2040023) (lf 138546787147840)) (node (node (lf 1286173) (lf 9150503893848021368884) (lf 1286173) (lf 1286173)) (lf 5839167571) (lf 3440927) (lf 9297969740255699828752)) (node (node (lf 57728185999369) (lf 9298167929425630068808) (lf 57728185999369) (lf 57728185999369)) (lf 15101305045) (lf 3408225) (lf 1116978477548355612)) (node (node (lf 1999029) (lf 129749620293640) (lf 1999029) (lf 1999029)) (lf 13282196222757233557544) (lf 116553870237726) (lf 1135019264605519902))) (node (node (node (lf 112709673787531) (lf 98960341893166) (lf 112709673787531) (lf 112709673787531)) (node (lf 15638012101) (lf 8707908128071660404772) (lf 15638012101) (lf 15638012101)) (lf 8389566573) (lf 1117010363385823299)) (node (node (lf 319523) (lf 123151745286198) (lf 319523) (lf 319523)) (lf 1540282755446358086) (lf 3506477) (lf 9150485859658302554128)) (node (node (lf 90671650296583557193433100) (lf 9298276022413756923988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 843877) (lf 3187075) (lf 9298077833243826683932)) (node (node (lf 66524279136297) (lf 129749754937352) (lf 66524279136297) (lf 66524279136297)) (lf 16980484331) (lf 1116985077504344104) (lf 963862685005758504)))) (node (node (node (node (lf 1597575) (lf 9298113868637915480104) (lf 1597575) (lf 1597575)) (node (lf 4362543153) (lf 9002947933666353479692) (lf 4362543153) (lf 4362543153)) (lf 15570960560) (lf 98966985769012)) (node (node (lf 9346855575561) (lf 1135017065582231598) (lf 9346855575561) (lf 9346855575561)) (node (lf 130306960629957) (lf 1044942872669356088) (lf 130306960629957) (lf 130306960629957)) (lf 3482023) (lf 900799095143383056)) (node (node (lf 30239724216359) (lf 963880277192015936) (lf 30239724216359) (lf 30239724216359)) (lf 2040033) (lf 3408193) (lf 963856087935860764)) (node (node (lf 11142328842871013425166) (lf 1098956382188716040) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 7315693605) (lf 79169334018064) (lf 4295344158))) (node (node (node (lf 1006706695) (lf 9297969755648862617644) (lf 1006706695) (lf 1006706695)) (node (lf 7822338331541218279556) (lf 96760781733910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905641074869) (lf 109955995164736)) (node (node (lf 14027202705) (lf 1135006070465806388) (lf 14027202705) (lf 14027202705)) (node (lf 53331750363153) (lf 9002947964452679057476) (lf 53331750363153) (lf 53331750363153)) (lf 3277077) (lf 9150359758868735950864)) (node (node (lf 31338833174537) (lf 1117015860944044096) (lf 31338833174537) (lf 31338833174537)) (lf 14765670602) (lf 3539285) (lf 9150359765465805717532)) (node (node (lf 97318323159184) (lf 1044926379994693640) (lf 97318323159184) (lf 97318323159184)) (lf 7449927719) (lf 85766403784732) (lf 116553870213150))) (node (node (node (lf 9597722763) (lf 9298059827641410191404) (lf 9597722763) (lf 9597722763)) (node (lf 40136939708425) (lf 7674638258362913259556) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 1135017065582231619)) (node (node (lf 85837127663780156267462668) (lf 9150539922645040398388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16309182611) (lf 3178789) (lf 963849490866290704)) (node (node (lf 128104984289445) (lf 9298113888429124780108) (lf 128104984289445) (lf 128104984289445)) (lf 16980353237) (lf 3539297) (lf 954848888547180572)) (node (node (lf 31339772796951) (lf 1044942872669356040) (lf 31339772796951) (lf 31339772796951)) (lf 16712016101) (lf 136347495456798) (lf 1008923970718318622))) (node (node (node (lf 112710479093893) (lf 4295409710) (lf 112710479093893) (lf 112710479093893)) (node (lf 15772262603) (lf 1098969576328593446) (lf 15772262603) (lf 15772262603)) (lf 16980541676) (lf 1117015860944044099)) (node (node (lf 1368227) (lf 963880277192015926) (lf 1368227) (lf 1368227)) (lf 1540282755446259734) (lf 3506479) (lf 8265060158517142978576)) (node (node (lf 90673421238057828838834188) (lf 9298276029010826690656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1892581) (lf 3416479) (lf 8265105201110486532124)) (node (node (lf 66524816023593) (lf 7674485122781442850828) (lf 66524816023593) (lf 66524816023593)) (lf 15906676941) (lf 94562496806956) (lf 7822230227550390878248)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298167911833444024360) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 614467) (lf 747675607227482126) (lf 614467) (lf 614467)) (lf 2007157) (lf 1008905279020490804)) (node (node (lf 44531361898505) (lf 1008922871206674478) (lf 44531361898505) (lf 44531361898505)) (node (lf 8707800064226900869260) (lf 1044943972181000248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3211529) (lf 1134986279256309776)) (node (node (lf 92370185240710) (lf 954875276826345536) (lf 92370185240710) (lf 92370185240710)) (lf 761939) (lf 3195205) (lf 756690503600504860)) (node (node (lf 26941189365777) (lf 108856348950536) (lf 26941189365777) (lf 26941189365777)) (lf 16443580645) (lf 963859940119330832) (lf 98960341893150))) (node (node (node (lf 1543626759) (lf 1116987273641377836) (lf 1543626759) (lf 1543626759)) (node (lf 1630279) (lf 936856480001851414) (lf 1630279) (lf 1630279)) (lf 9298276040563618513108) (lf 117653516083264)) (node (node (lf 46732801187861) (lf 963869282075672628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1712329) (lf 8707800060372300988486) (lf 1712329) (lf 1712329)) (lf 3375389) (lf 1008885487811018768)) (node (node (lf 26940786647049) (lf 8265060189303468556360) (lf 26940786647049) (lf 26940786647049)) (lf 8389402717) (lf 3490135) (lf 1008892084880785436)) (node (node (lf 64324987412517) (lf 891809487940616200) (lf 64324987412517) (lf 64324987412517)) (lf 15638257831) (lf 1008892084880957468) (lf 138546787123230))) (node (node (node (lf 15944059559947) (lf 8265096202707324796972) (lf 15944059559947) (lf 15944059559947)) (node (lf 57729796874309) (lf 1062939679261130788) (lf 57729796874309) (lf 57729796874309)) (lf 8121032761) (lf 1117004865827602499)) (node (node (lf 1288081172555055118) (lf 9298122882434240004148) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 12544308438262509879364) (lf 3211559) (lf 900799095143661584)) (node (node (lf 127555161366694) (lf 9150593979034708475980) (lf 127555161366694) (lf 127555161366694)) (lf 16980353181) (lf 3244399) (lf 1134992876326354972)) (node (node (lf 1396146674501828646) (lf 1044943972181000200) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 16712016041) (lf 92369915854888) (lf 1135030259721961502))) (node (node (node (lf 7527046280383705464964) (lf 136347495350318) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59928820162635) (lf 8707908129171172032550) (lf 59928820162635) (lf 59928820162635)) (lf 8389599329) (lf 1135043456478969976)) (node (node (lf 99517413531813) (lf 1008918473160097846) (lf 99517413531813) (lf 99517413531813)) (lf 14430134471) (lf 3506485) (lf 8265096187314162008080)) (node (node (lf 130303739076749) (lf 639588113840177160) (lf 130303739076749) (lf 130303739076749)) (lf 1925351) (lf 3383707) (lf 9298167905236374257692)) (node (node (lf 417835) (lf 7674584201973245181964) (lf 417835) (lf 417835)) (lf 15906480301) (lf 1116987276527599660) (lf 92363272142888)))) (node (node (node (node (lf 4630585349) (lf 918828887084220460) (lf 4630585349) (lf 4630585349)) (node (lf 1663171) (lf 8707745986390446866446) (lf 1663171) (lf 1663171)) (lf 68727329169461) (lf 116553870237750)) (node (node (lf 44533509398541) (lf 1117010363385823278) (lf 44533509398541) (lf 44533509398541)) (node (lf 13960298694) (lf 1098992666072973368) (lf 13960298694) (lf 13960298694)) (lf 3244303) (lf 8264898028930557345808)) (node (node (lf 1384489) (lf 1135019264605519936) (lf 1384489) (lf 1384489)) (lf 778315) (lf 3424585) (lf 774704900902060060)) (node (node (lf 35737416605737) (lf 792723697592205320) (lf 35737416605737) (lf 35737416605737)) (lf 15906676933) (lf 1116982327450206224) (lf 1135006070465789982))) (node (node (node (lf 11208351879) (lf 954857684640202796) (lf 11208351879) (lf 11208351879)) (node (lf 14430052551) (lf 1044949469739221014) (lf 14430052551) (lf 14430052551)) (lf 9298262528114529304756) (lf 123158389325888)) (node (node (lf 10256632915856606773254) (lf 8265042163909842763828) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14027432137) (lf 8707908152260916215888) (lf 14027432137) (lf 14027432137)) (lf 3490077) (lf 7822230214356251344912)) (node (node (lf 57727112224777) (lf 9298113886230101524552) (lf 57727112224777) (lf 57727112224777)) (lf 6241820701) (lf 3440987) (lf 9150395794262824747036)) (node (node (lf 93091568025198314593337380) (lf 107756703383560) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1908841) (lf 98960543219742) (lf 954875276826345502))) (node (node (node (lf 42334217674757) (lf 9298122878036193493036) (lf 42334217674757) (lf 42334217674757)) (node (lf 12101532530700077023300) (lf 8560226089090658467876) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16712114409) (lf 1117009263874179139)) (node (node (lf 15100780689) (lf 109955995140150) (lf 15100780689) (lf 15100780689)) (lf 14295916741) (lf 3424553) (lf 1116971880478670864)) (node (node (lf 26941055131685) (lf 9150548947436481200212) (lf 26941055131685) (lf 26941055131685)) (lf 1843297) (lf 3424627) (lf 7822338307344378200092)) (node (node (lf 31339772813353) (lf 1062963868517138440) (lf 31339772813353) (lf 31339772813353)) (lf 15906726091) (lf 918826693899681832) (lf 8264916056523206393896))) (node (node (node (lf 25840603766799) (lf 116553870213166) (lf 25840603766799) (lf 25840603766799)) (node (lf 59928820162573) (lf 7305793455477668479024) (lf 59928820162573) (lf 59928820162573)) (lf 211114555015264) (lf 7822122127965194256400)) (node (node (lf 125906229502117) (lf 1008923970718318646) (lf 125906229502117) (lf 125906229502117)) (lf 1761481) (lf 3506487) (lf 9150548910053085855760)) (node (node (lf 129754184654988) (lf 1062926485121237000) (lf 129754184654988) (lf 129754184654988)) (lf 1925283) (lf 89619861585936) (lf 1134999473395925022)) (node (node (lf 4362575901) (lf 9002803818478277361676) (lf 4362575901) (lf 4362575901)) (lf 201218077835366) (lf 123156241842222) (lf 963862685005905960))))))
set_option maxRecDepth 524288 in
private def p16926 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x944d1825514ba294c512825b0096296a08dc56f0a51045625c821080cb0b84197404980ca0bd4024411381ce0624089404980922cb44d1404994a601241c589a28093268c59680488173039c08a40498932150c26d8025145602e40248a468173039c1d68b28809301941dc80490936142c2aa821d004a010c123826106ce0f1a032ca5d134600d4032850b09362caa032c51d004a0eac11d406381ce0612025c21d1456012c1dc8246809700940218b19148e07c4532404988ae0092016c4d50ace1254023402594be11740168a5f072a29841cb8a6514a628ac2298467004a2892016ca53134600b40318a2b0096291c0e88041142a04bc01980e714be0ed4024824907b605442018a6314c20ebc0c483dd01720452031ca5f04ca00b2025ca5f005a010c132402d934600b40258003001e2974024824914be093c52d8399061608ca016c9a30096003c0018a5f14ba01241278a5b073209241198231069a289458c8a6514a6072c0dc802d08062984236846708a62372016ca5d009600b4032803f00c628aa060c26d065d012e025845d14bd015e1b6855107fe158c2ab404b80ae268a012c385009600940dc84b10916108205cc40109ba142c2ad405794ba0e345238a2b14be01241278a5b0732086c529812f096a0ec401e80e7042a092411c84d709aa15a42b38481095a12541138047046600a451289f7018202cc172800100ae0ecc29a8af1017100961cb8a650732296c025802502350196024824914be093c0a88a5b07320ecc1ed4063942a293c52f83b701de294c10a80490492093c25a8141012a296c023821b0732125c2b48481093a12b4113823315f200a413a8a2513ee02c4059804d162a0194031859302c602dc530858907d20f140e543918aee140c0fc438d8d7e297a113c2d305c62894532811b81662b2a024c11b0092010c4d1802d148e294c5158227075e298a113c12f03a2039c1c681148093046c0248a5e80970e641cb8b2714b501264d18a5d14560124529802d096a099c18882ff14b6012c25a8215076e28940598a2514a6089c29a851914ca15640dc82d5095d089e512853514ca0e4416a8226809328ac4d18a5d0092294c01684b50872012e523812f009614ac11c443994a60edc58b8a65144a072c0dc845d08a62302024c11f1456268c529802d096a012c24c854309b608e4523803f029a28545278095009108e60e88b1e809300b45158215023e268c25a804b0936142c28e845d092e15a4256851714a600340078a250166012405d82d304720b9418980e10d1e02f4365404988ba0ecc25a8215036a06e4532839708262c6c21c838307ce012208dc11b13452cbe10d82328967159c259411b8236297a594c1d102292c8610d80291651136613682a0871b12d426c411b871a2c841c683b701de047c08d4b2d806228aa595c4b5006a012a594c29104611156018804a871b0e3435f8a47006611541c54b2785aa29921c6c26514b90e2e25a804a86d3110c1c1404994c20e3452d838b14ca0e141b48367006a086c25a826705c601241198af90936001c014850b0a3a08f4172831306920a6413783c4964b2bf41c14b23876a098c1cc83da9643291c0978a529637104c58d4af589521312132c3b5043a099457a4b1b887a0b4c1718b1a963f039c1d88114963b083c36f4b1b844e296a35fc3b715d112d600d8a2488ab126c285851d0d7d07c60e88455037207c425a4b198006003c1d182e30465154e2118552830b06140894acb837202ea1e2c41307460e0a1c3c21b159509861248261078a0e1c52d4b17872e117c1ed4b15806e013400044b581ce12d224fc563093d1366295804a896b0eb401d81148183039c05981d1022a030426c85590969110610081fb03fa20ba081c0ed004e040a21dc44106e610ea589c57109cb15742724b1188361074493405385460a7c029808a961f0e9c085404f809e01ca586c04f01152c2e0278076823b03bc1dd811c9613086c1a38349046913f62b284fc960f013c03a4b05801a0e0a35fc3b10477085411d452b8a26125228dc51b0d8e106435f451b8836107437d45018aca14aa218c383082a0cba211c5670a3507c60f884d50ace140203dc43508e101e603c800500f50c6615680a484530d341148294851710c42118382850b0a1418c828a96070bac580c48d098d2bfe1a9847295fb09c41f04afb88e211cc209839d0705120e000848309010a36028828d00ed2be61cc822c95ef0ee429a4af585ea091a579c35f01c52bc60dc8a6495df0bcc1974561869a0cba245c48b0ac12bb61d3802b046113462b484d08a6b104c22644c38a6a130a575c34904da0ac414a4ae795ce130a574c0ef02392b9e2bb854495cb03bc1de811c95b70fdc56d4ae387c605a2257c4af01752b862ac84ae95bf104c21b4add869611ca298c5770a612b6e15f829695b312a42a344e38ade138a29ac5770ad5123624685348a6f14dc2a684fe95af13d42b284ba891f123c25380a48973143c254c56f0971124624884a895ab03dc0bc4ad38a1e13ce2b784f295a3087c110832e959f0b1c1754acd81860d140654acb874608ca289c56709a9124e249851289db157427644e98aee13a22b6c56f0ad92b262868ac78aee130a265c54d099512fe24884be958b030c02c80cd1587029425c856f0945) (q (ReplayFast.packedGroup 6 0xafe15f83f70811298e5768a6310292bb60f781e312092b9624f81f70315245648a8a6895c32c340018b0a959703fc1c14ac586aa294e1008a470422143c2718a52956b071c1c1843706a22b420c0c3f101fe0602555c54b01a1299e1ec853a94cb2b240694a6383ca1fe2530c47912ad18963f481e310e914f610f853c8bcb18940f185e494bf102420683d9035d02fe0cb815b041611841f2805d0c5a138456384e90f66031403f80bf11ce074e0c581d301a5297656380d694b711e44304a5388f2292a527c3b90899292e451886112ae056c3164a47833a068c4124485804e1212515c027009d289623c8814942b0adc31d863f15fa10241e883cb11ce0e0c087844912520d7405e80d70966076a48ac4791146245440a49f78a1a2b1c17f847913bb1f544828969134702f40694915821e2412460c7690aa2252a43dc8a300fe1f523fdc37306de1132019c21f00651afe56482108d1f06940ce87e8831b07dc0c6463191b622e418885928c5b0f942b3459388f223622c4c35d01ad15de05e835d01a915be02a80488ad30d14293456780ba05b229dc1a9017111ae15b840e817303dc0ac403b807602e2016c12b0059118e136846a84770d6456741bb872606ea01ac035047501b60d5806c8653118c19444dd841214ea25cc20d09710a661a48298877b082c26e423386ae11c2021c043077900ae01582328a770d0c29d41158686045429d456583fa068c1084563867e149a2a8c3430aa1157e1dc82f7045911ae23582948abb2c0c06a411181ae04440534001809a0084000454d885611ba25cc34501990a6613682b105310196032891105fa1eac43d86d700fe243c1ae80d7098e1234032891111be12e43d5454b8a9a0a82178c48d05e1019636b835f15e601942a582ad1216156e1aa80d080cb0d7c03243fb87f62bfa2acc36106620342032c9110ab20cd419983370672242c486891500ca1d2a2acc6d712221eac1ad887b0aaf01fc06b8ac70a8a0d822aac2b30091154602d80cc8a971eac43d86d700fe24441ad80d7158e151426483ad0aa2152c19883608aa31b5c15382ad12161364136854d961a010414f454b80aa1b5c43d86310c5a02940c8819b032e1fec41d854b07e20fac1fa83690a87150c48a454b88e6102c48a83d70a8711dc4894369888a0da20e6c1f7039a08420fcc19502b608440fc81cd839a062a0bbc3b302ed06ee0dd80e48a83003c582417788ba0f6a083c027074205dc0834001800202ea019c21d053d00b6019802d00c514fe1bb83fc8a7b0874152407b869e01ea29dc061019914b61f483ef070514ae1f683e7070511d6212843307050de61bc836f087905c619c852680cb0d5c1f982b304da11d4032829280df2cbc03780d082d705c40fa816a8a5301f415244d985661362293c20900b20332291caab13ba093c55a451f849609644e0451d86a2146621484708487022412182a28a2f0d5c23944db835a136a284c1fd032a142228ac9a714ce04cc525443f86fa10fa285c041045914260ad816c8a0f107c0e04505807e045a281c38b037d13ee02a816689130824244841f07ba15d426e4415882a08820afc15f037913e61c884e102d104161d0810489eb043c0c544df874a0e8423a44dd87ca0d0407a44db87ae056226bc42b08e113561f883eb0705133607b81c2898303dc0a844b985fa0c14487890d096b0d7405e8ace896713f426344b186961272257c1b9054512b60928a6a894f0f74297449f821e075a24ec3f508e501b61fb806d02fd0c7e18f82868937140416b449983620e4224bc1b702dd104620882828913080c19d8061019f02dc0674411876e12f21b5c39b02090c6602e807f032e035c18c8111875a132205fc39109c205b205cc4950966144c24b80e701720744059836b0222104405f43a7874e1222175c53705d5122e29982e686e30df41b8843c891300ac5974487853a0cba031c3af00c508ee127823a84df09bc1f040b98076074405c44858736041a14dc4fb03b10a5e14b832b05350b3e16780b4817f02cc05f432d865a0a8211cc26d0525021611c808489070a84136805100e910e621c8a55148a04b45264239893e08e2240c26d052911ae1cf8048887310e45288129149110e60988143148500065708000877b0ef41164421876a08b2208c081090510061048ac48197030c06540d3818a034a06bc0c501ad03d6230846a81cb039407a40cd81860332067c0c3019d032606180c881b3031406c40d5818a0352088c0e7022108f610a823c87ff145426643dd8a2a13021e3c54d0a950f162a6852c846b150c11a43b78aba149a1d6c55d094d0ca62b28328871b159428f438b8aca13d21c2c56509bd09862b78260848f15bc123436d8ade148a13ac57704e90d9e2bb84f88653157c20842e18a820ca2168c53f065109d629d832884c314f419441f98a1207e2124c50703f1091e28281f88003121c0004239890a000211ac489000108ce0768b0e8437086c57c411981de0462085c0ed021504260768108820b03b4082410781da041a08bc0ef022d08be10d822e8463086c11a422d843a091a110c22105a1089e10d823083e3086c11641b980862b920c2c21b15d9058e19582a080970e7c590404984da0a62012c025134601240a38a528093268c024802504aa297417a80490492) (ReplayFast.packedGroup 6 0x11c41f1835309a2082402c819702b60ea4252cab502d910be21a8051085d059e0ad8166809f00a4027442f87f2015c49888831086082c2b48059032e056c25e84e5085d0fe61fc843580a21d4a1fcc4a5086a12bc25684d1041201640cb815b075212f4272816d07c601442398331032e12bc02b808d12360fe420082a70556297c48844d180ae014442144ad80a2220a252c05700a224c4441884308c2082c2b4819702b612dc1fc87b303a6239a1fcc07f0f650f76206853d08110f0610583bd162618b21d4c2090ac623021c7cab502cd04f609e8a6a870b0f742684329873a0e5c20442f1935a267409e89ae850f02744c44057899a015a0e7c3e30a2d063e1b683ad050e0294135852882bb0b1c0a5c35d0ab905265868003160d03f607e8a51095a26ea07ec149026604fc521405780ae03f404680e306ae15d406841178d1e20040cd888281fb015c1fd808d07ea13ec28b817b02fe03f402880751002220c473892f0012066c08781e7022e29a20a4c99f024e26aa0a2c43307f211ba069c141028a04ac5364057899a0144400808d01c601441c7808d036a0bc4488888311ce043c2ad819b0f6601fc31e863900e2071c48d81c3082e0aac0788111014e0c7425084a5158e13a41c280d3031e062c0a4814b039e0ea40ae83c10652015a2bcc20d159915d60b981c28adf1354592456780e2038a2adc08d008a0bc4488424d849a2752268c57501e911fe4c389eb013a286a21bc98712f2024c4dc438f80a224c2137c437120d07de0ad856683eb0acc2b741d787d209ba0bec0f7035205f2051c42b038d014602881f7014603ee2158232814707dc02880fb120e075c431855b114a056c0fe819d089e06d40fa84a109c214343eb856500fe078c23f857909a2028c0b68167003a0e3c072455b80aa0174068835512b1075e07d88a5033a1f5c03f89070a76205c0f181d68a170f8c0b644fb87ea15320fac8a510c6056c27d87d680a307dc07d81f506ae03442858233095e145c212843307ce02340e180ed004e2c2c03b801300a20e0c1dc82a48a1707d4275c3f50a2d07d6483896f114a07940ce87d703ea218c0fe815b0aca13ec28641f5914a06743eb807f03e9075e0eb88a483eb241c0f288a5038603dc0ebc437102e142c10881f503e6062c27584fd03ad142e4ee850c89f72b1c03f832183a60c8406b44ed95a22bea261c1ff03460452257c3f315fd123e0ff8550886f205c08788a4885f059c07881ca86a30d440e141d3818a2b1c27481d3072101c6038855a885b142c15043f181fe10b40e540fb84020fc452380fb00fa1364217882510ea1e44448834107ca11e443d8447113a071c05e835d082e035426180f4885f080403f87890f86056c31684e50ae20ef420b81c681f70fc4523820103ee03ec43a88350f4a056c23c8905085e1314282844711fd10be271862d11ee070c1aa835181e213ec06841cd891e132207dc5e501f611142238443039a17fc30188250f22227405e80d3098a15b40e38417085a0ef41b488910a5a2bf20e6c447148e080423081c70386105c217842d01da03c41a880c5039a15ac21b84c9098e132c276848d03f2216c25a8856886f111c31841cd818a08042308ac709d2073428284af07210d462e687c90c4a0da419e84e515fa15c41f180f481f7291c1008479042211942308a630faa218445180c502b6071c0e1841301e203ec21b835101a201540b384e109d207341c845e58a1a2b1c2f284470cca1e444d1889c8ccb1794223850f0ada138c2868ac7148e08040e381c3082e10b407680f10c4a18c606b8505062a199407a836907c62bf2312c5cd0f120da40ad8ae315f91796523820108f2143c271808d14960acc1368355155514f61eb81ae895f056c42d43f187e20674347853b08f2228a1f8c2010c62111422384430a760fc403e853d095e21d43c8889d0c4a02f41ae821115920352257c07f0b92135457e8383085a071a1f8c6310a76110c2238445011a11940da83f1040207dc48a82010ce2128428682110bca12bc47887a511fe1fe4022835d0222028c15580550ab623da257c2010422078c2f184ae8ce32b1c33889dd0f4a141447f453b87ae14ea4eec36709d2043c0f18ae4922b21d43c8889d0c4a02f453282108ce31df428288108c63023423281b507e2080423c894510f607dc31884c9158e0eb4286821114c606a407b817900aa01c405282ab12ad18c6338866d13ba112c22484af89aa2bf456581c283ef0234071418783ee061c0eb42f187e212bc15b88e71086220c05f891b04da136414f807d046e08fc49487b30a960d7405e822901ae248c26382c705e1162607881c28a0b01fc2c444af87e218ec31f8631056e12bc1ea84450812110c26a44af8f66239c5338801125e079c15b888300fe066c08784af14d214142018a148a0b0adc57644af8a0a12ba1f8c4610c62080415b83f1148e0c4448a8a5308f2297c45189050faa21841f1815b018a27dc0e180f102d213e427084e903992bc602c8569158b142455ac4e50979294e43d81e510ea01fc3d2491581c62b14068854b04da294a1f8c631056e00cc533891514c60f5420483eb07e20da431081e30bc52456188863114ce1a3c15b8aed07a20f2c08c891508062bf407181c70386104c0768ab495db103c20481750385))) (q (q (ReplayFast.packedGroup 6 0x4421e808d09d6038a03bc19d039900460468007002227bc257807686330d6c18c460b8c8a183c0f1860a93df10f404689ef06ae038a4f7c43d011a034407149cd80ba14224e5c30d07b510f61a5830f08e20dd41c080ed060a070c21e41cd808e01fc0e6499f85fa0c3c4c5c37b0702113233bc2c7005d19ce061850d0a1e0e44254816114d917fe0ca82108be717cc0ca85fe8c070d4c301466d832a0452302c6770cda11e433945f78bee064c302497781da070a460c99f14d1141e0d885068c8b077c0f486188c8319dc32284770c8119de23d847d0ced0f860ee898686570f9c239832b07c10a360ee88c081230a3404889771316026c4f749af80a21b9203ac0510e050026004800300e92336230833d04c11fae15a80488af30d5c068456f872e2b7a296c44b08920e0a16dc1b70d1d011e1ad897c805f0cfc05b82da803300bc00c8046800315e400084b8828f0d6c0a3836084e309c4150400f801e15ba295c00f11990da6007836889ab003c26a4475801e14aa22ac00f0a5910e600784748517003c1454383801e0e0a00bc00f002d007600e8454871321ec28742a587560e22034c7eb0fda07943f94067801e019c034417980fa297209ec33906c101ae0358178827310e409c82a5024604f24d0c25104ba272a09cc137024204e44d743b7948a293409589a0854b29a40938a7a843f073406b421d817a0572045c255139900ce1b08013876e1522007c00f057a00ca007c21d001e087c009808b05492b2e1f98516894f0fd423742db8aba129c16d4ac981aa2bd42ae44d786a6135a55ac1ab15570fd4206442383620784259424d84b609321e1c05b0821011e047804687130e241e14035884600d2218c21d086115861368560890b176c2ee81dd0bb105ce0a781730909297e56c836089df15e457a80d488530fcc21441bb83fe297a011c023037507e627781f8822b082408a4a6d8412033252fc20914bd29ae26e883094b70e6452d497d80fe035a048c28d012a024404c897c92ef028404f897680e70024001807294cf0dbc1164a6581da05ea1d4c3a9160d297e106884694b700a45974a5583fe0332166c3350666245a05ac2cd0169294e0c281f10746072a528c3cd15d1292e1cc8b2e94930cdc19989268ebf0ce419a83330ebd291e4bd89b3013e270a521c209033e0452096c97d13be0a044e640d381a6290c09681431359290e06989af02522712149c3530525286e1f683f3046127f607680ef02a91a76076869c93571e0c26e870a80d301a400b453f86de14fa3b3c33706720cd43b34005800a000c04549a5855a242a40dc5ed032617ea3f1c33706720ccc3b647dd923a211426e87548d3b03bc0a8439f873e07c2178c1ff03fa0804398414795ce0352099c7fb15bd04c634e81310266049c09f82f082631a740a3813105e104ce4d0813314891a7634e89ab024604ec178469d94aa292409789a48d0f1a1c34e42f785ee121a3edc337066a1f1a34cc1971101068634c81a08f030cdc19a891e8d430abc49d469d8f061e3c0cb868c834306844fe869d0fb9068640d87e303421ac234cc7db0d311a26195829e8d0f1a243c0819d0d0d1a260ca81a30d111a760c981970d391a6e19b83350666253a34cc6990d42067c34d47db834606740d287da942b0d641734699832a066434c49fd8336064c35149f78aba27ae57a857693ab0d3c2394429869e10a20afc0c3016e057c2ae410382060a5a466c34f051611c22adc0b70ab6157231fc41d0cc9179631f85e511b518fe20d88cc8a8318fc2a083828a5314a43fc87f103ba2002318c63111b526ee0f481ed125d26ae5368125138915062a080130115109e213846e933f04944d940f981f205424c3c1b10965033e102833f019d063608781e7031a127a4bcc0c3018a1c42053c4a1014d245620b8664919b106446648c1836219920eac1fb0381060e0c181d488630ee4218487b82b6080c123468f840e03d21d0c3a102b106de2718247036e05a2338c1dd0d7d199610284d10ab918fe008800d0115179620e89648a0f08142ae8ad70a0d140e28188b90bca22aa281c63f0bca140a31fc92f03c2239a31cc41701e906fe0d881dd037d18c60ee89068a330d3c28c4625882e11ba268c0b709a1180e1f9846c8bcb07740f288d88a0707ac48242498a060922285c4e30a1517361a983f30aa910a6214846c8b272b242bb45758a1a15922b4c59311710e6e185892282bf12dc25d83910716057a084c02707360422283c0b70a0d1576102833f016e032a2adc4bb071606f2259c0bd06ba076425980d4837f084456981be8a7b015414b45298a5222ac0f488e68a53077c0f188b889a32b5c0e04385868a08341c284b8895b2bd426e447f9406270c0478a1c886f07f40b4416d83fa05b21bec39b072e072a1bbc37d06ee1132217c4b303a90ea601381ca851b10dc23f808f012e27f205fca5b1085015e1ec846a80a3014405f83a90a2e0f9c2578233086610941ab8057011a18fc31d838301a22b8421783b903860a8c15280f9051902fe02880be874b070c1d281c6817f24c402b884311060ea405f891b06aa0344046826d0566152a191c27107f9046e1b6811b05060c8c16b43f987f2220a21ac3d5081110be08381c287530ea421a43f9833a065c42143a9895a10bc1fc807b08de) (ReplayFast.packedGroup 6 0x163a09dc3c30276174c23d85c282770f0c1ac813b060618aa09dc0c506b2118419b813a8787097c2ce825f0cea0a0e12f828306ba172a141c25f0c7a11e433785cb018a014430b828306161972148c1a300190a0e23082130432085c19e841f052100ce02a803305050e1e12f863d05d311e433742bb821e076a12fc25f08220bf431b82bb01860cfc2e1835d070e191c23082e9017a186a1c3c25f01c2163c2e1841105760bf431b82d3070e17f428284c509520db42b183c30bde0fec319441184be0c1431a413b8432085409d43c38426085c02d834305050e1e12f830d0c5e0aac149863285d3086410a82e884bf0c3412f80e107030c14002425f8702097c2e2438187020e1c12f838107860bf432943c3843a18721c0c30507020ede046838d861a001613682b1069213642a5800515d6118c597438181c20c141c0844f061a0a4c1db438784be0c14328438181c20e02168c35d05a10e0612f8381061e195a1c0c2fd061e0c3410c82170b42199c2e780c506ba0c1432f82930cf223342628380852709b4160834907e61734149846d00520e1a1c0c97d0c0d097e18783c309621194186825f060a03842188381082216542c38585032a0d0c1098219071a13721c0c1ff06860c3410982190b2219241c0855103460e3625d81150a02114c16b425f81ba16e406e83c3096216ac18685b10426086410a8217060a16cc19d80e10afa0aac02e82830a4a0e34280825f08a20b5a1e1c0dd061e0f0c2dc84790b750f0e187830d01c20edc2188411078510c632684110b4104ee09d848a88230aac1a943c388f2193a1dbc5a108f216921d8c2330a2e0e741f38006845f08bc0f8800314cd0e0e0f8839f074611b21c0c30d0c9e12c42f8437f88b608ca1bdc061082213721bac41d005d0da61f1840885d304ec29982e886a7084c10b848f06860f0a170c0c50432085c17083ff01a90c0e10c821505a302f4174853907fe15da15dc0dd0b5d0a4624d82d080eb11e403a428f80a21b72145c0510e09099636f84770dc108a636e8705033f11e4381418b8d4225620a0c10f0336062a09dc2170432098209cc041084100d62f288d912c6107c4b7401d8762007401a849482530af455a4123935e22fa003c0070a59019e0038066801f001c0074121800e14aa08fc007086103f6003836881df001c26a40ed800e11d2042c00708a901ae003843880a7001c1454049800e13b200bc0070705004600b800780a60dec1ba804901da03bc003801101fa047c1ed82ff1315014e03580a30092001c3058084802301ac00386450022048c07081390092067c003806b0c8a014c051860f01e604ec09481208277012407780ed133a05040904139809217b40cc85ea824701242c6819f0b05014e02485f700a611f440d406b809203b4077800702721174024811f06f60dd44e583b68093001c34e804880a717cc31d40498bba014c008858101c201ac2d485e308fa179c02980070c8a17542eb819503fe16f42ed8123158e14340248210824715dc09d406b8b7a014c0088581000e03b403585d50246178c23e85e70bae176c07d81950bb2003409dc4470bc1048e00880df0b01014e13285dc809325dc24240158a2a005453b812513c5005609f8127136100360fd8670800f01241148007001a286c1a782e308e100360248053057a06ac114837f06ea0ff4147829104da003400a838109b20a7c2438aef0276157a024c00704520dd415d8053015a1fac1a68b2f06a602bc02481228577001c1148375044e014c0578049035a1204091c435076d0126114805306ea001c15d8b09015a012409182268453267c1818053057a08a41bd800d076e111c20483d5045a02ae05582a289030dec1ba840908de11cc22c8689131608fc1ed41e983d2290a181c22900a602ac15e816308e508a602980af00a606ac02980ad00a602ac1f18229060603b407788c08607014c0d685d70baa177c2ee823101b616a2118c061158a1372114c163090104ee114822082470c0c11840538af6048c4cf80530afe168a029c99f0af6014c0d4812304ca04ec1bf837b06ea03bc1c08541088e165c23d86090ba218a4334807f021e02f4508459780a21724310866107c21852132c5e908f6267c2f1413b8af6267c302412380a617ec0d485dd0c32043c2c6837f06f60dd4077838101da15042e0807f1426048c50b4053835e15ec02983b707ae27f2029c38106ea0dfc1bd8541001a13641fe82b900a60994204412381de04ec09189848b172a4c5508257153d15fe23d859a8af700442c58a450c8200442bf858d01ba15ec0ff81910b3e0794108850d158e15dc17e8596948b2914526835701de03b4239840302a9293618780e2948b00442c08a45069603bc07688c108e52916008858101de03b407185171183100c0984641802216342cd847d0b3d0ede32086050c75021607780ed076e0484460404d806e013404242a584aa0a92164c2c90ac10e5e1cb839508d906fe0fd81be82430644090424d84ae0932242c60b0909057e104815e836f080c0db41f98a2207e24eec19913b90e861ca83a08c5b082c3164137866e04dc40c847d100926b60cb81cc826f0cdc199830b101d048607780ed076e048409b89ac8ce319c42bb49ef882e0a320eac1dd03620752322c3f514c910f60ee81148023)) (q (ReplayFast.packedGroup 6 0x11f41704013866a08941b0801305090b861ab849d06fe0dea144c0f706ae127411f891910821ec418c888082230c4448740f781ee24b4088823f033a228207bc111047e03dc0e2c2e105d103de11f811107860f2c1b4828901ee06741b640f7860a24ac472823f02220e340c88921042a22dc07b81c50ade05620e2c0f703890f2e06e828887870c3c144438d871a1ffc0ce87e6871b06940cd888086d31d440ce87348513044411f82e105d2044411f82890222064411f89291102066c3ff847712560d461eb8445088603bc20542e9904606744204289833a11ec44e411182220ba4088896b125a0444144885f047e22841a8877302e212dc56380470fa50d46088828910be228411f87d30632011c23e8955098a2b1c4b6835509c614342b2890303c6204c1eb80d100aa01dc28482a706d10a26088828905d303743b982e9071a2552174c111125a07fc11f848f0952143c481830f042207944b64289822225ac11f892d11421f4c02384c5158e12a428682e912aa0fdc1448773067207fc52a821100aa11f44b6835111ae1574185896086a305f440981e312050a26088823f12d622843e9828905d3011c563854506b60cd4174433b86b6155a088c11106a20f0c1878305047e0c340028479113e1f444a9894300fe016c155833a87870d44088830f01ba11e43b8435182220d441c6c30507190d461a88751047e0444440891900b61ec403f833b05560c34487435181ba04420e9c1d308360d420e9c8cb08322352088c111078622741008461047e014446987cf00fe11e44b483cb10b623fc0ad807f03ba074c2ba43cb888a110c47f80ef001e07741e78211081614340d489dd10210f0e23d811086a3107c4af41119252013411f888112521ec402384c509c612a4062811108c20f0c420820b02b605c4123875106aa23940d88351116d0f0e08883a38566084a1c3caf502e10dee44f885d0fa20c644a9417f82fe017402d872a82ff214402c8760822308fc494888112320ab43d8835b00fe0c640e681111082015423b892b0426111415b8443121e03bc022817f03521ffa026c477125500ce019804c800300cc0004235806608d21b6c479113d0c7e02d831e86a70b7c2b0433d867a107c3474341832e056c316433b958612e218fc07f014a12842518ac706da0c7c4be432f8362127a181c07d09b10ba6156836085c3068c34c428980e2255211fc23f0512037434042898db60a2435582e10d690a2614486ff047e11e4258870085c308fc14486ff08f21c041a584af08e61bb41f1823083071314263824709fa060a16cc4450886003a144c30f047d097e1f28230847f1bf411f870104be1a0414486db08fa1bfc28c80a3094e1bd436089ef0d9d0a2612f8681047e1c0437e86ab04121b6c23e86ff0a32028c37a86c10d9e15740ee84a90a1e08440ca86b484bf08fc38086fd0db611f41bf86fe847f1bf423d86da828b129c1fa8145084a003c1e58408842f0f54210421388861114077800f079e102209dc0f709b5014e1d181f0806704ec029825f08fa11ec33c84af0cae173c313835b00660a9c15483030c9a08fc33340338276014c23e847b0cf200cc19c8213042e0d4c2d0812906f617e212fc13b00a6190c23b86470b86186c2fe805306b612bc31983030c6e097c15382a90c5e08fe11f844b06561a24024425f8066014c1ad833906c215142a38ac70952011c26e858f025217ba09dc25f0276111c31b82890b85097e30d813b8602014c23d813b0cd60d6431583030ba504ee18580a300a60b641ac82e10276097a170c05306b2171c181861e85b3196c09d861084bf183418185be8277014c019855d016e12ec280813a80a7097c311825f00a6198c2e5828986ba0c0a141c195087909d6024832f04330f7c23942158362078431f405384be014c32e825f042a19d431e86230892112c01980ed065611bc003841708660a3430b40538892112c12f82150cea0d3c076846d0656014a10ac25f0c7a0ba412f85cb042a0d7413a421584be00cc1a2846105c2188c22380bd0cc504ee109821906660b62019c13b0066097c10a8283051219d4331825f0cde097c31e8213043212bc2758341067617d4119865d0c0207f420b8623032a0b5c0f2852f09260842144c13b042a0a0c1448387076219e21c3c47d042a0a0c3238289076204ea1a0c51704660f9c2258052851300cc10a866708fa18da141c38708f611dc3214215827600cc1bf8215088e18da10ac215088e19aa13ac4470cc5085612f844708f6198a09dc0330b6a16bc12f85b708fa111c2dc403384be00cc2db835902760c0c2d6413b8b4e00ce12f813b01b609d4019859d05060cec31e80510c2e0854286851d0cde07ac2b284eb0be9085618a8219042a14c4173428384be19541418ac704be172c282860085070d5c10982170a4210c40e78288806704ec1ac80330b8a0c0c30e40338276036c141835904ea0ab419a8213042e00ca141c28304e900ce01985788507163c23e837f0b4109d6208828307860d641a0846108f618cc1568219042e0d842e18545018a09d2141c41104be0a0c2ce443180aa0342208c5a50cb2097c33a833506b20ab410c821506c215142988a148683097c19b83410ca90cee12f84110cba0cec32a441186660cd4328413b81b62b2c09d43c388f6) (ReplayFast.packedGroup 6 0x2dc0d68105080614fc21d81190205033e0678816820714a401a8a5914de2a841378127019f289440040b7825212bc06788e70f6602dc1dd807b1252248c1c580eb80fa058a067c1e90f860a540f480b700f60eec4a5821d12a102de14480b7095e210c0f48852816f02dc25788b903d2231205bc0b7019e1ecc473892f084606f2067c0b7095e0a540f489570f86108c17d8950819300ac08140b781b602dc39e88691172102c25788c4816f02dc06d822b10e902de06d89790406140c0ad80c9125e248c3a988e7083a0cfc05b81b10382033c27884f700aa0dd41c883c512360c9416e83f305860db2064c9790406140c0ca81610eea241407581b10192086628784a282c3140c10c81610f4a08543e44161832a080c108850f09520fb40b0429591ce07a447b422b91461cdc10a889684170e2444841bd85f624a20dbc22b052905862ae820b001a23f2064c4f30952032c06481bd03820c6c0b28161036d07be1c981ef11b107ce0f984b288230d5c26f8410871712d458089a2865b009413f8a5683d30cb443a882503d221a403d83bb112e227410e879083d3036c39b88750f2207740d8806103fa13740f484b709761fa4563838b0aee227417d889703aa02dc45181bd01e2136a196c32d106a036c3968789084a20ac03d83bb10ae087442d4425836207741f0885b05f6215c31f828910c10cb606d843482c70af4196816305460ee413a440b82b6065421281150462028c53183e3035a118a1f6c2bd08160ca41f6846e886b056c0ca81fd065610d421b80a300f60eec268811504620e3c53183e301e206b42378159079a01aa268c7110e8a1da410e876e886f109439e443582b606540da842504330864388442583fa04541c780f1084908660ad819503fa1d1400681dd0ede128c286832100fa0af422582a102c60862212c52909b6140a1ddc44b0869069e02a81a68577079c05e84b50a6e0aea0a9c04907760ecc0a940cf840a033c20e84d0872726ec0f5881483ab075456b80ce83ab02dc0ea4321958e0c820eac41d03a9069e0d38ad486eb210c0308752846b0b1c1ba41ef83de1fc2075c8d9016e258a074c0e901d60e42105c95d0aba234a0cccafd01f905b609c82a081db056c10540e593ba1434041c19903c60842040c42501d9017e23080c507120f940ca815b0402131456384cb09c615b4123850d03f205b421b83bd0366128c041808100be0e4c11a81e309a603921c7c061071e1372276c2bd04250e260ee81b10712128a273c19500190006059800089c3087448b44d5918e11f445944c991c211f447c44bd8f5a11f43e24433919211ec459417b886605ea252c6f1129a21542b18764894707f42ff44a1924a11dc493449f907613743a5404d809a24b224dc20d07ca056c1c24497855a0cea24ac75708ee1d521d0c3a107f9124657a87dc89171a1437c86770d8902ae1ab8471057a11cc20980ed07660ee4055840e890b19fc26e86a8890307f40ff872688eb13741548a5e88c70af4206438589ba0184252420b84160f9423084dd00c212dc25e83850722139424b4459907211dc41b435185520ab4374417982f212da0a2c2b702890a960d48350827f04fc152445581fe013a21ec4590add10e6104867283f307f40fc4435865601ac23783ed000d10ce23e847b12b510c6475847711d1109e5358740831f151c0c785488823042c0138578880311cc237834f06f10f4620e87cc812b0254511438d943a29e404a89c284cb0cdc19a889481ff03fc180818107ea129c27589d5082e0e3413283cb8dbe19f436486d9042a1af2132c47d0df21b4c342828d0d890606132847d08f61c1a07fc0ff00e22bca07fc3cb071a03fa0bdc91f08ee247207fc0ff15e505ae3da84770f6d03fe180840107960f9c0b58449089601fc02380ef001e132407f8181075a05ec02a8191014a0a9c16083d10811102e195800688030c041e5838d08f611f44ad82ad114e1f64224844b00ee003c02a818087970f2c1fa851715e50f2e579830107960f9c0b5835b008e2b1c2a282fb0d360bfc160836087cf221c23b888482d705ac3da43df917611dc45e43cb88fa11ec48488dd114e07740fd87d90787067435f8046871b129c195844b00d50dee17a834286db088c14b4219843201221b4c33706721d5a1a1c26d05660a7a16ac51b05aa1be218fc1dd0a0d023e0478a0e839f073c3e543158352112c22480ef001e0f4c20542e985d222ec499841f12490ba658888bd083222d216ac707083e1b12045c523049a022c55142c1855e269215cc333066a1efa0e7c41f08321e720b5c47709d61eda027c0f7039e0d2c258816b07e62b2c160855509b2013c11c41c589c614220bfca0f14120b544f9416b847e03dc0e784b1038a0ba40bf834b05720a24238832b00920ee4186830508e60a8c1bc81c307c601f40788369063e05ac27084e7158e12fc24880a50686035c18a85270ec20aac3ad43438f82123c387431f90a21cac3c3882310960d0c155831e86d324644208751121e0d0c155840085d303740e742e1801608b2142c1eb0ac9073e07b81cf1596038a0e7c0e3050a2544494823f01ee13ac42d805d113a13ac42d805111a60a244b481eb0aca143c27181cf0a110a1614284af01ed0a26222832b088603f40768426850b038c07b823f0512)))) (q (q (q (ReplayFast.packedGroup 6 0x24fa199c76d043a1d22009c1e301b60c443b3820900260cb627088e080270d64172832d017a20c447188df00c2004c1f281d6865b051c0ae82a912190ca6454821d116908263a7821d0e81078e276830b01b60d641948037041211ec38a87c70f1a078c3d442098e161eb43db87af0f0601841f2801306221eaa0f1c15b032a082408a80f103c6136c3bf4329865211ec38a87c70f1a1ea4141879486531c2c3d687b70f5e12243c14313924a20fc0f088e28543150c23d847d129109ae47a884f1186139c4474261818a02f41ac846108ee2494163823b0a6614e413083ff04d6268c03e82a085e315ac1de42c5858a2aaa175c333024d0816102855a841308241c740f381e61252054c0a902c50a561a6829481970b9406542dd806e21a216dc1b501950076127801c85970d6c56442c986b20d6c3d842b583ba2422054c2b30b9a02a41644089856a02220f0c0c5017a0782164c3f30819085e2238216816306b4058429f884e23820c5c35f06a2062c37941e183620d640f080cf03b20c94175429780f60eec189429585960302074c4910aed03561c38504800315ac2b98ac7097e03545638461018a035c074800083af24b405e88ea8393121437541bf80ce0a5a0b3c167027906de199833a81130d341368089010e019c0db801082df017c2bb4101881a103c1e48084819700dc0df8101009e0724065816f01b613b405182f103ae11ec42f41d782b611ec0ca8773071e137407884a909b6143c4098083120505be0df81010392032c051847b12a9032e3d880cb123104462b884e50b1205ba065c35b009e032c496830b1242075c3a8811104df13b4420411180c20f940098110819710ac27d80fb00f611bc18888410ea224841f180cb121d0726080804f006e0724137829508fa11ec4b680db0ee2240414d812910b90a6e0ff815b032a137425b816300fa0c8214ac47d0fa109be0e48101009e24ac3d8835b08ee24b406d875101d6131425484dd02522102075c04f01d6035a0ebc0db009d072608081bf123211f44a94101860206fc01b81d7020211f423d829b03920eec079890904e62194137845484e707fc23d847d02b60c640ca8385022a06041f181e3057a20640d6840c83930a6c23d847d052a0eec432831901b606020d3c1a7103104060eb81bf006e0a6c14f82c904de0a6c14f835b016a0eec24a816109ba12dc56380d700fa0af413882430542001c1398329002204040e4429f81fe0a7a164c29b052a036c14fc3bb02c20c640c0429b877605ea14ac0db08a909be0d58249857a112c206844901dd075e1dd816a837f06fc0eb804f042f0b0c13684d9088a022414f8443042e08620ebc1bf03ae11f423d84af12d9075e0df892b08ee12bc49641c186860b2452741bf837e00dc0e0830103ad08ae1eb840e83af12bc0de822b08fa11ec178890905661364225807d0892021407281d7081220641e98006845712bc1ad8369092a058415984d9089601f4224808501ae075c20484c5000e12a41cc853d14d9064e0ad819309e90866042840883d30abc19d41c186aa136417b8342837f12bc0df87b108f61f4a0dfc4af088e05aa0dec06d08a905ae0b5847d08f61f620ccc33706661f320c6c49f121500de01b8867031a00dc23d828910d9063601b886b08fa219a0c3c0bd028d00de0c3803708f61e3c1858301033100de0c3830b030e00dc051889b0602228410e887881970184009c2a9002500de0518794800300dc00080ca830f06340c3816900f606f444f8899043a21da0dec07b08fa0666440887f043a21ba0c6c3bb02d1061e3c7847d0f2505a61f3847d08f6229a0b3cad902e105864228477108d05061b384e90336079c0c681870281049e1578360823308dc1a1410f83fa06540b3410588fa11ec46e40fd878e0d82079c47d08f61de2067c1b110f60a6a064c1b1021e15dc05e842e817f081c230856d05b502be044822c815b02b405781ad11721e6c05b88db08f2236405f852910d206b43f888ab021e02b41618409088e0f244698119017a28b205fc3ef07d203f2057c0af035a200405b88170efa03143f4846103561f7c1c487f8815f06b429480af016e02fc4988467016e24c423088830356210c0ad820301e61ecc0628103049102fe05b80bf0356218c07980af0fae031405682c3035a06ac1f180c9016e2294431890712ea0e2205fc479015e119c23083e30356064405b80cf017e056c07980b70356110405682c3035a03240828127120904160798104824f06c44b98248820b02b416181ad03560324204845f14b1033e0d58191104a03cc0df8874815f06b429481ab032202dc057893110c6229422080ce815f06ac0c88461040e02bc42188830f6603cc0ad80c509f2040e0d888e6815f11e405781ab032202dc08180bf8f1220d405f8447001a216a081c2070322033e079815b02d2138c10c40af91461e4443a8191088e003444e40ad815a040c05b81ab035a02bc203836b0332033c09380bf02c204120ccc0af02060f3c0cc40af815e040c2044161937603cc19689f4824f15a446d410592b2298448d40bf817e218a081c1ab02060c2c05b81ad020a100c29f80cf023204c2081c0b7035a14fc08185290232049c1ce843f07f9049e05b81ad020a100c2028311073e04c440b87f11016201c20f858a8207) (ReplayFast.packedGroup 6 0x1ccc10a887e81fb22143c7842310dd033602684af017e03ac00980cd009e0ec417d82ff059a0414160833a819b013425780bf01d60cac0da801305ca0d6406680fd12fa1314254810102420ee408e81190af20a9c57082a2823b1f74211829e82330d3c208857900aa07340c881530341040616683130676057415680bd099103f61ac80130f5a1a1c3c182ad066a080c0ad805d02ce0d8438585470a16145a075c0eb08fa004c05f86d3002603ac23e80bf0d2a01340ee86b9095e0f84378804f08aa0ec4357866d0d0903ae05f847d009a004c25780eb10ee1e4c44981dd07c2013c22a83b1104e130c39c40eb809a02fc009835f01d6013c1d880e281d70674257847d036a0b9406680fd03ba003407584bd0f160f8c08a85170e2503f63d3883706321322075c19d08fa077400680ab097a1e2c287805d0389033625383f50826100422640bf85120136009804d030205ac1ad816912fa2b1c2a280cd017e0a8415782eb09420bec07b8101067502fe0268013030205ac0b480cd06b625f426384fd086203bc07581b1098a03141ec82b708d60bfc2048191035203dc1f181610846056c43d8933063602fa075c80308ee2012066c47b08fa07ec15a83c281530acc10c404d8602013400980f701d60a941888065019a02a443786b1020202f41578146819b004c07b80fd018a04040f486c90dc21a8c0d880cd0aed040618b833703ae052a07ec359002603243db868d0f06118419b8207055e056c1b085450a8e14c424c84e3064e0d0450a81190f5903ae00980f7009a1114152844306220474080819d08f60d6407580c90f7a077405582af061614440cc80fc81d70474080819d08f606d413583e1055e07a407581cd066202140fa411d88f6004c06b83e10d2d040623d80a907c221e2026c44701d2013400980710566110c0d7810081df077c19740ed856e084a074c01315e502ae0fd8210809b004c07b804d054e004c10981af08ba103a026c359009a099405483610a8a2b1c2bb80e8809b03ac02681df015503ae06480d706760cd419b88fa809b04dc0c3804c81d321bc23d887881af004c36a847b0d9103263d0847b0f5102ae1ac80c9065e1f6c07e84fe81531e5423d878e809b1dec23d877e8027035c009804d08fa02a407683ed05b62352054c04d08fa035c00980e901520fb44a987d1015604a444f877110ba0a6c48040e9809a07ec23e847b01ae004c0b4890903ba03a40de886502b60654251850d02d60c0c19040e9809a11ec06b847d002625b40b4817b02d60af4225844901b603cc13980ef10c9013606b8013009a03b41f680e8809b004c02683ed01d504163d0870b0f5e08543da40eb8152246406d875102520b243d88841095a03aa026c0d7020a004c1bd804c820b035c009804d086205ec0b580db01e60af4121811d05f60412077c1ab01de1032082c1b101ae004c02681b505d210ec25086650596074417f8a7505520a82076c2db00ad03a616d88b681af0a2400982db01ae111c45b847b11ad035e144844701ae11ec06d801311421dcc074821712a903a623d801301d213b442f40e9832a04540ee890281af036c00984470f6224b43a880d7042e246206bc881018a03b413740cd898a118443d40af80062ba2036c577017a03140fd800d03ba06c40c14057820a0f7a017c0850819004e06d801300da00bc02b847d015e0334257834f093a01ec23e80d701d200dc1f0887681d30d3c24e807b13aa0f8c118883707c220b206bc47d1126132442a84e7118d0336009806d005e015c05480db08fa02bc19c83590252058c03e80d7098a12a452a80cd00c2253410e88f8819b216410e8836815f02bc03d874707c21cfa057c76b043a1d1a02bc02f00da004c06d8057015202bc19c8359019a0d3c03d849d03c60d8407488e1084622ca074c34f093a0d64154816300fa035c26284a906120632066c32d06b20334094816302f2109a066c577043a131425484dd025220fa057c4af015e0d3c474849d01d102be492821d11d1015e017806d0026036c3aa873302521c943a0820903c201ec39d402f802612bc06d801300da015c23e87130f8a1e4c01787cb069e01ec3d3849d0f3a0a0c3c5402f8f260d641af82c7015e1e2c0d584a7058a105c14b802f0f3902be19c84dd046212ec25483e30a02151c1b0827b0c4a0b5a02bc013095e036c009806d0e160ce425e878f0f420d6409481630f0626ac03e84b7095213a42a3819306c21dec15481ad00ae1eaa036c2890027069c0b480af034e11f423d8909015e069c06d801302d603cc0ff847d08f60ce406182c30aee131456384a90a1a03340418055103202c403e823b00da219211dc577099602f40fc8325029502be0d38431034e004c0b58359017a15dc263848d015e0c2411d8acf124d08ee23b823b124902be17284d906860ee405741a7842e004e06d801301e609840ff847d08f605ec3b3816902d609cc432890907c215dc46e84c5158e12a428680cd0106069a139c47d08f609cc484426184c2036c009817b0ece05ac21880bd028e0aa418482a084c3004c06d876702d60af421880bd04c2057449340138616004a0f1c5450a8e2b1c2548577053d004e27681e301b6004c23d83110ece0ccc1a888fb043a253a1a8c35906a202f441c847511e90d460a3815d0552)) (q (ReplayFast.packedGroup 6 0x3c14740a5801e15a2026c00d008e003c36188ab009a1e6a03bc00f0dba014445c4047801e0144349821d0da10076092801c801b037403b830b001e02943c880470d26067403b800d0f92107c054878902b60f0400987c28153003c052804700ee1a4c0078791033a02a400780ab0f4902a6007850d06ce1e9400782a501de1df2052c0dd008e029400783e110e9029602380a50a0a1314271800d040e1184036805700ee06d4007801311ee14a41a082a510690296023800d01ba003c35b846100da1b4203bc0dd001e011c0068077014711e43ea4077801a011c03b800f040e06d423c88a30a06015a03bc00f033d011e06e804680d7065c41e4047801e00343d98037001e1b74007888300fe03141038461008e210c0ad806b0206091a035c00f098a268c4734047801e0e6c00782c706ba03144418505098a15b4466833d008e01c448d4047801e220c03f827704f2087c1528116806f003c497800f006e1eca006c0dd001e01ac00680470f2222942758825052221d2035c00f001a037435b400d81ba003202bc19d0d7e1412006c00f008e015c38287d7033a00344834057808e015c007806b09d62b2c3c487c30a2e01741f1850909c6143c14282890fa901ae0ce835703f614142628ac7095e145c24e84e30a1a0f8c10881eb0512003c4ab89cd10c1015e00780470d2613ac00786ad001e065400686d0809b01fc1c54047801e03743d9893106fe24bc01bc42311cd004e1d18056801f01ac009804d008e11f40078077006e067405280a3095e01ec16d84bd05720d64156836114be151c24784e30e2613ac28b878b07c607f40fb40a580d60134023847d001e0a243ce40778d16028c34a400f8026011c035847b009a1e7c0b58301009e0d6418581990d2e00dc03b87c7055a0d842a384e3088a110c0e183a501e2003c3c6805d021d01de009806b08f6011c34b804d006e06740b58301009e0d64185819900ee0d8405485490e2a0eb41aa80d100aa0c0c05240778026011c0b582a700ed02a603581ff009a00dc009804708f61e7c0b58301009e0d6418581990d2e03ac1b083f70a8e153c254849314aa01540be877f01060322035c04d0026011c3cb806b0776013c03d87af058e1a3425780a3097a0ab415c82c906c2297c2a285470a620b9c11b80a909d6145c3c1868707c601740c740a98026011c34682ad009a1e5c03d87af0e1626ac02d84a7082e051408d82250f5501ae023816b00261a3403582a7055a1eb403bc213015101ae023804d0f2e0b6c0b58359006e1edc19b801301d201ac3d683610d1a151c27183410f060fc416c406b808e05ac009807100af0acc054404780ae01ac05f8077008e11ec065404780ee02fc009804700ae028c188818a81970c4416040bf80260d7c2b38077054e004c02b80a9888a0f74221808480ef013401b804700ae01ac18580a3015201dc02a833b066203443f140a980d6011c02b830b014603f2023c0570512015c0098047088e03da023c06b008e0ab4054804d086502a60358047055e015c02680a908f602fa054c8c3088a0f5422180a8817f01340668328808f013401b80bf00d60134023847b020a2322023c06b017e032c0238ac70a8a015c0268781020203b445840cb809a032c23d8077105e017446440cb809a22cc18c8828817f01ac0268037017e03f423d81b711a102fe035804d00ae02fc01b8047158e15141fb834d019607d403b40cb809a22f419b8101019502fe026803700d602fc19d40cd80ae0134065c307116102fe0358047099601fc062804d06360cdc45e882f03f222ba035c01300d6015c180804f01460c2c06580bf02b9032e00986fb08f61b6205fc0bd01ad01ae02b804d00261af423d82890d8d015e0268057065602fc24e84a707ea0fec19880370196033403583b308120a9c19d40cd892e0462065c057017e1274198801301fe013c1fa84a70656032c03580cd017a051c1d982a7081102fe02b804d006e035402384c509c603cc257807b05b602fc28b857907c6015408e82ad0992138423e850910a904764d68077107e087441840bf808e13142548013017e0ab426484a508fa1382079c04d006e035402384c50952015c079831902e20464565873b08fa1cfa08cc04d09a903ce026882908fa20b206ac04d006e015c00980cb00f60b6c0668577098a138c06a85170af20f8c02a80f3043a1b62079c01308fa142435740d580ae032c25782db002601ec08c80cd80261b4c23e86c88197013400986bd08fa1b1202bc05700260604026803701960a9c15782ad054205ec13683430a960afc1318ada8197004c0c0804706b603340798071020a05ea02bc0130302013402b835b05b6032c01b8047098e123408e82ad02f60704136834306ee1fec11b811f05de28541aa80bd058e03cc06a8458823b004c0c0804d006e011c563854506b60474079812100aa1562090c013030226b403b8160823b004c0c0804d006e011c563854506b604f2075c35901d504662bb80bd098a057425481c8815707740554105866a0cea080c359024d03f6524833a81ab03540b889eb10e503ae0b3878c819b2b1c2a2813c817f1d7c19d404d802603ac066868d0d9202fc36f804d0656108c02783b1089619f409082150db1033605f80eb009a004c066888510de03f402783b105f6) (ReplayFast.packedGroup 6 0x3ee05b80ff0152281c2288a0507b20a5a064c0b7039a078c07d811b0226032427d84d70a9a052c0e283e304620782089c0b7039a03ec089811a81f703ec0374113816e031c089815502be129c28c8417051a069a0afc1b102be02dc2148603122a069a0afc0b70296031c03c805912e2057c18581a6822702dc27d81ed00f6135c18881a7038a01e402c8a5301aa089450040398072144c089404780f60eec0d38047009d082e06581208413036c036412180de038a060c07110321194038880d083e1fca02ec3490181016602c81c500c2046a02cc05d00b20482089c3af0225081e02c874c840b2a3454a824f138504a616e819d02a5016e02d805d0251080e0a98127037a067c10a815c8117080c045824d1341080e045820304b2092c4eb4203939e094c55241fd81e6067c0c1815d02e20aec0de41dd81c202fa0afc1dd0362081419f815f087202aa0fdc34b08e107b60658147016e052a094c70903da1cc4094872100f60eec3948723043a1caa094c72503fa1cbc09480e10cf61c7c0fd81eb00ae0bf439541fd861e04a20f6c725025211e4187872e837f0d2411c404980920142017c2c3005d004e00980e2815307b405481ed037e07b406580fe837f079406581e281130a5404484d8810b02140df41f7815a073a0d5c14708f2050205fc0bf03ee06ac15e8249081e0ddc3fd83b3002e104c0e341f7817e07d622d81c6817f07d40078249017d07d600780db049201b20f3c1bd03ce0572080c12b020211e409b41f381d6058423c80d6823b074423c81c8815b049c23c811c801f003c05640b7801e02da0f7c00f06e900d600780348247003c09141ed801e140a0f4c00f14c5078e00786d083c3003c35b41df801e22920ebc00f12dd07460078958839f003c3bb41cd801e1b720e4c00f12ad071600786ee8387003c3a241c1801e23c20dec00f11cd06de0078904836b003c48341af801e24f20d3c00f0ded067e00789228333003c44b418f801e258a0c6c00f12c9062e0078940830f003c3b74183801e24a20c0c00f12d105f6007896a82f7003c3dc4179801e1c420b8c00f0f6505ae00787d482d3003c3494167801e24c20b1c00f12350586007891082bb003c4974155801e1b0a0a9c00f1171053600788da8297003c3564147801e218a0a2c00f10a505060078842827f003c430413d801e1f7a09bc00f100104ae00788168253003c3964127801e1d4a092c00f0eb904860078762823f003c3b4411d801e1dd208dc00f0d0504660078718822f003c4044105801e1a7a081c00f100d0406007881481ff003c38140fd801e1c1207bc00f0e6d03ce007888281df003c45140ed801e1f5a075c00f128d03a6007864a81b3003c49b40d7801e251206ac00f0dc90346007888a819f003c42640cd945a28bc09589928193003c36e86d103ba1b0a05fc00f117224a4276803680db003c07080b700da25ac3eb800f016e236c02f8987120d01b600780e1017e01b430988d30f3613b410b882b11560b740b788c480db003c05f80e112f21184036876f0e22003c276872d0e8a1cdc0ee80c880db02fc185800f017e038406680cf12ba1f2447e800f08c201b444b40cf801e1224276885b0f1227dc41a40cd801e02fc070897908c213b410b8853041623da064c0bd019d02fe00780cd01a2033406480bf01c2003c3ea800f1146003c4b7846100da2412066c0bf01aa003c06640d5801e032405f847901c21f5c0078423120d032600780c9001e02fc23c80e111b503460708968819b11e4070896a8193038446c40bf801e038405b406f801a013c1808030809301243cc84190f3d012620d83d080630374009402b936629e404e89fa803b025c50c40138026003402782fb05fe00ac024801d04360e641aa806e803b003c281800f05f600d421d8a3313922a4c02680c9006229f40a7814d14b229bc17a801d153100c605f819d00e900ae007800d009e0bfc17d8013009210ec01a80cd0056003c01a843b0026003406481550a062a8451989c914b200c40dc8a9904aa0eac11e8553027d03360078503001e2a844e48a9304b624444a28479128d032606480cc8093003402782fb06ae08cc1b88379009103360d081af14f9032600781ef125e22e40f68800817f003c1fc40a7871a026405089888147003c48886e5033a222a038c071101e106c3f74071883210743fa4013801a013c180801280bf003c318401381ba004a028c1cf0fb101360078228802701c400984eb001a013c028804d00ea0c5402f4075801e228c23c88a480bf003c03f805f08f2080448280e51029017e00788db120e205c0fd80e480a3003c48d892f001e1ecc441807f11ce0c5417f8065022e20041558141008a029a026c00f01461f5a009c00f0dba1c0c27584790e09003606e800f001a01d4007800d009a02fc028800f001a013405f80c90d261b4406686ad001e1b742cc857700be004c37740cd801e1a4c36e800f040215dc563850d010614ec34f40c981f601da05fc00f0d8622ac3cd88b9017a03141ae807f01b2132c05f8461040207e402b882b054a14a205fc00f06fe236a03bc00f05150136007800d009a01d616e80510d6d0136006804d001e01d40078077017e0324065c00f00a10326382807b0ded02fe00786c311561e6c28181f300ad01d605280750153))) (q (q (ReplayFast.packedGroup 6 0x9e17b8138803b023400e830d05fe0c44184800d009e02340288129004e067407b80ef046a0662013c12702ba08d40cf400d801a013a00ec10301ba0c3c17e8305008a02340c88365014e0f3404a803f02a200740158a2b004e120a015c0fb06ca0644048802b15d601ac02d80e501e205fa00ec191079a025406e808d0962130421d801d027201fc00282e90292083c015403f811a0644574803f012201cc25884cd003902561d38a4b015e054203fc19100fe022c05080cf1571022e4ed80cb13c1007621d8191003a083c174808b13c202644c7408b81420252040c0810115029e17e830506ca055c0ac8043014d01160608045011a040c17e804f01ba0c14080836506c6072c1d3808d0322034c107801d00560ea4083823881a71ff43bd821d0fed0306022810302020bf4182836503960e9c06080fd01a503061be8176808b040c06e830f05fa0c1408080c101d601141b289e11392027c0a181351302279408489a881d703ac3f6819d0fc103ae060808d009e041407f84b101d619dc38e84790e3504163fe86770e2d030606084b101fd04060808103811a082a080c30505fa0c3c07f84b1026503fe04681a081fb010c02a40c18182069417440eb811a03ac0ce81a50fc903ee07d81a3033a208207dc83f032e21fa078c3b30a69015e07886a701f6207c3c2814501ba120402b82fd10a103ee0f2883281e303840a240b793ca2b0406a8abc810b024c04e8982810707a40428136801f020c0fa800e8107004c07881ad016e04040428089010503c60d680b70202021406d81dd032203ea042c1e903cd020e0c880b7035a036c0ee81f7037603f405a8345010605740a081bd033e1064078856b077a03d40b183e30586090c225834308121124591808481e303cc0a0810109d203c40c9408383ee06ec080807508f203a4041813f02d614340ad832101e30c0c07840fd820207f403a847901d2020c0b58593030103ee00980b701e307dc07880fb0282058c24d80f281f711e408e8a43027d03c609e8119026e045408b40ed85fa0122075c87f0db2066c3fe40e988f206da01ac25b00690116022803481cb0aac01a40df84b200d206cc2570069035e12a803481ab094c01a40d184a200d2067c24f0069032e12580348193097401a407b84ce01ea045c1fb011501be06d806e80030d1400040a7874e015203dc3050435017e0f586ba803b029c1c6801d136500ae015807b148d016e02d80350272017c0d1820680bf20f4107805e80d7083c035887c80cb11fc032828713d902a602f803481470914151408b816e014203fc9d3155e0284542407b8142026c5014065812e024c4bd405f840a147c4df825315150156134808b006901460658048809b0bbc18e82ec809301341808048809b0134023c465008d0126071800d047d00d601a8051011a0122028c0a902c10126032803580a200d41c0803500fe015403d80510092017c23c86e880bf01440248035018e0d2c25880a307c611ca024c0490192015403d81e5006a222424784a908f2143c447856500bd032602a807b03ca07fc01a819d0422143c254848f060a24d423c8563127612c442440b987d61032055c3e308c50156187803480a3038401ac03501aa032c037801300a2012401a812308f201ec18f830b035d00d605b81f3009200d4180818a806b05ec06280ab016e03ac100846101d200d42628ac70996138c28680d10106040c09d84db019e03c40b781f9021e036403e8055058602c2055c301041101ee3dd80b9122602ac03d40b981ae0e04055c0e101ad01ee03d86e68153038436b40a380a21b5c35286e304621aca03fc0dd00a101ee49c807b00a2037406b407b811a123c25b8ac700f6035c446850505fa013a03dc48f0952143c0ff808d00920794108856508f2028c0ce881d0962223a02fc4b110390146092870d00920bf4182875b043a1d62024c8df038201243d1805111da11e425788f480a3070406e81c100a207044388743091e12dc563850505fa23ba028c0e10d95012618788f2806b15dc0bd4031811a01241748035083e00c43bc855d0952143c453819d0156242201ac967006a017c0e94035806a0edc174894d113201ec3b5848f096e2b1c282805080f70234006405f85fa00d2024c0350092037c0184049806a017c46e82e9115a21ac024873f08d2119c4678af100fe20b407280c1062a08740e9405f81c20b5202cc1ef02c5004e02f8059011a0a24065801280ef013c00680e280bf016402f808d0241017e046807680b3011c07e805901b6059c0e780ed03fe077c0da805f025606b403d807d0152051c0ad8195064212dc28684dd094607440f281d7058608aa054c4c1017200fc528407b836a077c02f812b035a02fc15e846309b209c41d0405f83fe020c286850f09d212a405f814709ba064c18181d080b3011c0b380fd036a053402f805901b601ec0eb81df039e06c40b3863f031a02fc04481470cda074203dc44702f90166023816701fa0b941044047819202dc023806f001a0eec11f404780b202dc24e834f034e129c20b811b039a011c0f14059816e02a40f18059034e01ec0aa81b1016e0bec02784b302d1016605b811b039a078c02c8417008f0a34023815480b302dc0a581cd023603fc05481e30c06071403c805903aa055407d8a430209) (ReplayFast.packedGroup 6 0x104c0e38014800f000402480210006011c00480190016010401f800d005e013c003801300ea028c20a844d04ea104c0e38031010601ec04280e5011d004e11b80210df21a5416382d10da5001e0238003003200fc027802f001a010400480010092008400380f108e2071c018848b0122100c0108087010600c40728013011e01ea00cc047003100260238049005208ba001c049007e014400180050011000e02380030036012c204401d806202dc00e80d701a2278200ec9db01922ae200dc05500330ee41164003808e0124000803f00a2000c52d84210152005400d837d001e05cc0e584170031006e010801d16390066024802115be016a00ac021010e00c402d400380b201b403c40018056011c01f802f0022003401e8049089e006c021808b006e00cc2108139076a000c0048027002a071c01a844f000200b454f89c901be2a4a000c07d00f6053c20181a9004a00040578019012e2602013c059072e009c236810b07b6100c0a840358a36114c0324033806e00ac01e80470092004400d808b007e013c017800d006a006c021844f006611c43fd8409081e071c1918175035204c4034807103d6041201bc02b007a011c02480110036113c57b401b889e006c02a80a908a603c402d401b80a6086c00d403380220ee4216402d889e0f2c0f2805e8057012401e8029807e001200dc01b08ae114c05b4027810201da00fc01f004e265a00fc01f147a032451d4023804628dc04a89988047008c06a80df1469006e00d8029152a032454b402981ae035454d4027933603444cc402380ce265200fc0d501ae28fa00dc9c3138203444e2400f801e02b200cc27f00ad00563fd8176801f003c06580df136d003e4da80d514fd0006007800100220264024821b149600a4031400f8022000400789d913be03444f1400f801e032406a8aba801f2afc06b8ab680030044007800100e601fa007c011005e00040138015131a277c111800f008e1084028803f001225fc13e8060802b011c000802701be2884520801f0446003c021842114e6014401f800900d628a4506812f00760062007c02b006e08e2000c00f006e026c000400f8022022c01c829d143e011c0118aad012e2acc00a8ab11472010c2108a7101ce0624513801b016600b40198a831416003c00680088073022c00a8ab102da00bc5774023802a27444f18399004607c41138003009a1082011c39900c6017401482df165d005604489d105ea0efc04980431362061411789a7002a264402282e305be121c4f4898d0046133c01c89e681130224045809b81360bcc02e409b8116024e1a9806300ba00a4597837306de0b84110408b8092011c117408981920044556408788be10ea042c9e50116274a030c09300c1020e47c891d0eca25344ad831f118d00b64e88a71005a2aca012c025010a27e203ec07d0106283c04d89e08107028404f898080fb27fc544809d137901ee4f88a23013a263a000c1bf000101de56e800080eb0e04000406f80f6000202ec05d00010016002800080db0a4c00040638532000202cc4b10001013617c800080930c14000404785fa0002022c347000100fe0708000807b0c34000403785620002017c363000100ae1a4800080430c3c000401381ca04b2008c3650001001e57580018022040c02482bd001e1034207839507c6004c230802b02e205740de80c500a200fc10683450002001c07980b907d2050402c816302b600840a9841b09320bc2010c1c7022218e2000c02b037a05740c18171017a0d74009810300920af4007840d005e014401f8345041a0b4c1f180370aee13bc00084c5098e03d425484fd091a114c25c81db03b20134010810d036600f405d84ab0a2628c451780cd00c500ae0818049017e040c023804500a200fc0818013008e01b4015825f023901b60818049011200ba033c0cb132d00461858010806300c416a405181b60142030c6cd0d2201240768305009e0874375404580ea03ca008c01100ee00be0098465008a00bc21e81c6808b036c01f801100da06f40b8819f030627dc0a9402f801e0af42074011802601bc0088045007d0046052806f088e004407481bc8023031c07182bd048602fc05a8465088e004423c802f027e019c0e4825f00e9004606380e3057a090c05f80b5001e111c0ae814100c215ac2b984e9097e12e402c84d9068603cc03e80870372064c00880f9026d018620c800f068a083405580f4805f02fc007844708f204fc041806103920d0c1208449005d020e05f8447027e0af4061846508c212e425484bf0a1e029c04180b100fa07e407740a7888e128c03a40a5888e03040cf406f888e01bc01f80a50406029c060c479031d029e23c831f036d026604c80a680a30374028806e815f2abc507828100af059402b40ad815a2a02053c0a7155902b64dc80cf150d029e55b80cf13bd015e02b883c8133026406580d513a1026655380df13b100d601a809901be03644e24035951a270c01a8a9a813326fc0648a8e812b033c51d400f81c2003a02dc05b157227840678aae8117036401a89e080ff2afc06f89e280e7036401a89de80d72a744e380df1521016e02d8aa901aa274a02dc0df0115015e02b8854808b036c028403f8386004c056844702f2061c05e835d0616047c2bb84c7091a2b3a015c1ab027d)) (q (ReplayFast.packedGroup 2 0x1a540178047001608fc024800700060024007840300c5003e00f800d817a1b4a005c0050002008436f8007081e0d0c037800f041e02a2004c021070601bc0298a53003900160178047011a001c00080490042001402a80090ff60ddc16783b3002d001604687fb000a07c2004c02100aa0ecc20a844d04ea) (ReplayFast.packedGroup 1 0x7a004401f8005000e00040108047047e1a54001800d0045000e00280010042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16926 : (runProg 6 (evenMask 217) (s16926,get4 s16926 0) p16926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h64 h76 h80 h103 h108 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127) u128 128)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u93 Z1583 93) 95) 127)
  have u91 := (R u127 (R u95 (R u93 Z1592 93) 95) 127)
  have u87 := (R u127 (R u95 (R u93 Z1594 93) 95) 127)
  have u79 := (R u127 (R u95 (R u93 Z1595 93) 95) 127)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s16926 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5368 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1504 29),(R Z6982 u92 92),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2810 u39 39) u56 56),(R Z4403 u87 87)⟩,⟨⟨Z314,(R (R Z5536 u87 87) u96 96),Z314,Z314⟩,⟨Z1943,Z7644,Z1943,Z1943⟩,Z3319,Z4762⟩,⟨⟨Z929,(R Z5695 u91 91),Z929,Z929⟩,(R u108 (R u76 Z2278 76) 108),Z3581,Z4892⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R Z6728 u68 68),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R u113 Z2519 113),Z3986,(R (R Z5208 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5424 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2972,(R Z4494 u91 91)⟩,⟨⟨Z372,(R Z5575 u87 87),Z372,Z372⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z7720 u92 92),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,Z3392,(R Z4799 u87 87)⟩,⟨⟨Z990,(R Z5732 u96 96),Z990,Z990⟩,(R u45 Z2304 45),Z3671,Z5089⟩,⟨⟨Z1213,(R (R Z6795 u68 68) u92 92),Z1213,Z1213⟩,(R u113 Z2555 113),Z4039,(R (R (R Z5247 u79 79) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5458 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u103 Z1808 103),(R Z7372 u75 75),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2998,(R Z4542 u96 96)⟩,⟨⟨(R Z536 u12 12),Z5614,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u120 Z2070 120),Z7805,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3458,Z4832⟩,⟨⟨Z1006,Z5774,Z1006,Z1006⟩,(R u45 Z2337 45),Z3741,(R (R Z5127 u91 91) u96 96)⟩,⟨⟨Z1330,(R (R Z6830 u68 68) u92 92),Z1330,Z1330⟩,Z2644,(R (R Z4210 u79 79) u96 96),(R Z5279 u79 79)⟩⟩,⟨⟨⟨Z267,Z5500,Z267,Z267⟩,⟨(R u108 Z1846 108),Z7541,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4674⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5654 u91 91) u96 96),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z2170,Z3527,(R Z4857 u96 96)⟩,⟨⟨Z1101,Z5841,Z1101,Z1101⟩,(R (R Z2457 u16 16) u44 44),Z3848,Z5159⟩,⟨⟨Z1417,(R Z6860 u68 68),Z1417,Z1417⟩,(R (R (R Z2731 u85 85) u119 119) u125 125),Z4290,(R Z5327 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1508 29),Z6993,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R u120 (R Z2887 u119 119) 120) u128 128),(R Z4414 u87 87)⟩,⟨⟨(R u103 Z333 103),(R Z5542 u87 87),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1949,Z7664,Z1949,Z1949⟩,Z3325,(R (R Z4770 u79 79) u87 87)⟩,⟨⟨Z933,(R Z5705 u91 91),Z933,Z933⟩,(R u108 (R u76 Z2283 76) 108),Z3595,(R Z5058 u79 79)⟩,⟨⟨Z1167,(R (R Z6737 u68 68) u92 92),Z1167,Z1167⟩,(R u49 Z2526 49),Z3997,(R Z5217 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5432 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1749,(R Z7267 u74 74),Z1749,Z1749⟩,Z2984,(R Z4506 u91 91)⟩,⟨⟨Z382,(R (R Z5587 u91 91) u96 96),Z382,Z382⟩,⟨Z2041,Z7738,Z2041,Z2041⟩,Z3397,Z4806⟩,⟨⟨Z994,(R Z5738 u96 96),Z994,Z994⟩,(R u45 Z2312 45),Z3708,Z5095⟩,⟨⟨(R u120 Z1240 120),(R Z6803 u68 68),(R u120 Z1240 120),(R u120 Z1240 120)⟩,(R u49 Z2576 49),Z4126,(R (R Z5256 u79 79) u91 91)⟩⟩,⟨⟨⟨Z164,Z5464,Z164,Z164⟩,⟨Z1818,Z7495,Z1818,Z1818⟩,(R u127 (R u123 Z3037 123) 127),Z4563⟩,⟨⟨(R Z692 u16 16),Z5623,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u109 Z2115 109),Z3464,(R (R Z4838 u91 91) u96 96)⟩,⟨⟨Z1010,Z5786,Z1010,Z1010⟩,(R u109 Z2357 109),Z3761,(R Z5136 u91 91)⟩,⟨⟨(R (R (R Z1358 u74 74) u89 89) u94 94),(R (R Z6836 u68 68) u92 92),(R (R (R Z1358 u74 74) u89 89) u94 94),(R (R (R Z1358 u74 74) u89 89) u94 94)⟩,(R u120 Z2659 120),(R Z4234 u79 79),(R Z5293 u79 79)⟩⟩,⟨⟨⟨Z286,(R Z5516 u87 87),Z286,Z286⟩,⟨(R Z1867 u68 68),(R Z7567 u92 92),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u64 Z3171 64),Z4686⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5660 u91 91) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z2211 u44 44),Z3536,Z4866⟩,⟨⟨Z1117,Z5854,Z1117,Z1117⟩,(R u49 Z2493 49),Z3868,Z5173⟩,⟨⟨Z1424,(R Z6875 u68 68),Z1424,Z1424⟩,(R u120 Z2763 120),Z4306,(R Z5335 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1627 u16 16) u31 31),(R Z7055 u75 75),(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,(R Z2916 u59 59),Z4447⟩,⟨⟨Z356,(R Z5554 u87 87),Z356,Z356⟩,⟨Z1969,(R Z7692 u92 92),Z1969,Z1969⟩,Z3337,(R Z4775 u79 79)⟩,⟨⟨Z957,(R Z5712 u96 96),Z957,Z957⟩,(R u108 (R u76 Z2288 76) 108),Z3618,(R Z5068 u79 79)⟩,⟨⟨Z1201,(R (R Z6759 u68 68) u74 74),Z1201,Z1201⟩,(R u49 Z2530 49),Z4011,(R (R Z5230 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5443 u91 91) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1761,(R (R (R Z7349 u75 75) u92 92) u119 119),Z1761,Z1761⟩,Z2989,(R Z4516 u96 96)⟩,⟨⟨(R Z402 u68 68),(R Z5598 u96 96),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u103 Z2058 103),Z7754,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3418,(R (R Z4815 u87 87) u96 96)⟩,⟨⟨Z998,(R Z5745 u96 96),Z998,Z998⟩,Z2329,Z3716,Z5100⟩,⟨⟨(R u29 Z1255 29),(R Z6813 u68 68),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2591 49),Z4151,(R (R Z5262 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5475,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1824,Z7506,Z1824,Z1824⟩,(R u64 Z3063 64),Z4595⟩,⟨⟨(R (R (R Z722 u74 74) u77 77) u94 94),Z5636,(R (R (R Z722 u74 74) u77 77) u94 94),(R (R (R Z722 u74 74) u77 77) u94 94)⟩,Z2133,Z3489,(R Z4844 u91 91)⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z5802,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,(R u109 Z2362 109),Z3769,(R Z5142 u96 96)⟩,⟨⟨Z1368,(R Z6843 u68 68),Z1368,Z1368⟩,(R u120 Z2666 120),(R Z4246 u79 79),(R Z5300 u79 79)⟩⟩,⟨⟨⟨Z293,(R (R Z5522 u87 87) u91 91),Z293,Z293⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7592,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R (R Z3207 u94 94) u125 125) u128 128),Z4700⟩,⟨⟨Z883,(R Z5667 u91 91),Z883,Z883⟩,(R Z2215 u59 59),Z3563,Z4873⟩,⟨⟨Z1121,(R Z6059 u92 92),Z1121,Z1121⟩,(R u113 Z2507 113),Z3877,Z5180⟩,⟨⟨(R Z1437 u12 12),Z6898,(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u120 Z2773 120),Z4331,Z5347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5415,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7107 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2958,(R (R Z4470 u91 91) u96 96)⟩,⟨⟨Z363,(R Z5569 u87 87),Z363,Z363⟩,⟨Z1974,(R Z7702 u92 92),Z1974,Z1974⟩,Z3357,Z4784⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5719 u96 96),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,(R u45 Z2299 45),Z3637,Z5083⟩,⟨⟨Z1206,(R (R Z6771 u68 68) u75 75),Z1206,Z1206⟩,(R u113 Z2551 113),Z4029,(R Z5240 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5452 u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1787 u39 39),(R Z7357 u75 75),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2994,(R Z4533 u96 96)⟩,⟨⟨(R Z480 u12 12),(R Z5603 u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z7773,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z3452,(R Z4823 u87 87)⟩,⟨⟨Z1002,Z5758,Z1002,Z1002⟩,(R u45 Z2333 45),Z3724,(R Z5112 u87 87)⟩,⟨⟨Z1323,(R Z6821 u68 68),Z1323,Z1323⟩,(R u123 (R u113 Z2615 113) 123),Z4179,(R Z5272 u79 79)⟩⟩,⟨⟨⟨Z261,Z5491,Z261,Z261⟩,⟨Z1831,(R Z7519 u92 92),Z1831,Z1831⟩,(R u123 Z3080 123),Z4615⟩,⟨⟨(R Z750 u31 31),Z5644,(R Z750 u31 31),(R Z750 u31 31)⟩,(R Z2158 u44 44),Z3503,(R Z4852 u96 96)⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z5809,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,(R u45 Z2383 45),Z3823,Z5150⟩,⟨⟨(R (R Z1383 u31 31) u59 59),(R Z6851 u68 68),(R (R Z1383 u31 31) u59 59),(R (R Z1383 u31 31) u59 59)⟩,(R u120 Z2673 120),Z4262,(R Z5310 u79 79)⟩⟩,⟨⟨⟨Z297,(R (R Z5530 u87 87) u91 91),Z297,Z297⟩,⟨Z1934,(R Z7635 u92 92),Z1934,Z1934⟩,(R u64 Z3277 64),Z4723⟩,⟨⟨Z923,(R Z5677 u91 91),Z923,Z923⟩,(R u108 Z2269 108),Z3572,Z4886⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R Z6719 u68 68),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,(R u113 Z2512 113),Z3888,Z5190⟩,⟨⟨(R (R u29 Z1483 29) u31 31),Z6956,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,Z2778,Z4359,(R Z5358 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5370 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1505 29),(R Z6984 u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 Z2879 120),(R Z4404 u87 87)⟩,⟨⟨Z317,(R (R Z5537 u87 87) u96 96),Z317,Z317⟩,⟨Z1946,Z7647,Z1946,Z1946⟩,Z3320,Z4763⟩,⟨⟨Z930,(R Z5696 u91 91),Z930,Z930⟩,(R u108 Z2279 108),Z3589,Z4895⟩,⟨⟨Z1149,(R Z6734 u68 68),Z1149,Z1149⟩,(R u113 Z2521 113),Z3990,(R (R Z5211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5425 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1712,Z7149,Z1712,Z1712⟩,Z2978,(R Z4495 u91 91)⟩,⟨⟨(R Z374 u16 16),(R Z5578 u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),Z7733,(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,Z3393,(R Z4802 u96 96)⟩,⟨⟨Z991,(R Z5733 u96 96),Z991,Z991⟩,(R u45 Z2306 45),Z3672,(R Z5090 u91 91)⟩,⟨⟨Z1215,(R Z6798 u68 68),Z1215,Z1215⟩,(R u113 Z2556 113),Z4042,(R (R Z5248 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5459 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u103 Z1809 103),Z7489,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u127 (R u123 Z3026 123) 127),(R Z4543 u96 96)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5615,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u120 Z2072 120),Z3460,Z4833⟩,⟨⟨Z1007,Z5776,Z1007,Z1007⟩,(R u45 Z2338 45),Z3756,(R Z5128 u91 91)⟩,⟨⟨(R (R (R (R Z1354 u74 74) u89 89) u92 92) u94 94),(R (R Z6831 u68 68) u92 92),(R (R (R (R Z1354 u74 74) u89 89) u92 92) u94 94),(R (R (R (R Z1354 u74 74) u89 89) u92 92) u94 94)⟩,(R Z2651 u56 56),(R (R Z4211 u79 79) u96 96),(R Z5280 u79 79)⟩⟩,⟨⟨⟨Z269,Z5501,Z269,Z269⟩,⟨Z1847,(R Z7542 u119 119),Z1847,Z1847⟩,(R u45 (R u29 Z3124 29) 45),Z4675⟩,⟨⟨(R (R u80 (R Z827 u79 79) 80) u96 96),(R (R Z5656 u91 91) u96 96),(R (R u80 (R Z827 u79 79) 80) u96 96),(R (R u80 (R Z827 u79 79) 80) u96 96)⟩,(R u108 Z2176 108),Z3528,Z4859⟩,⟨⟨Z1111,Z5844,Z1111,Z1111⟩,(R u108 (R u80 Z2474 80) 108),Z3854,Z5160⟩,⟨⟨Z1418,(R Z6869 u68 68),Z1418,Z1418⟩,Z2734,Z4294,(R (R Z5329 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5398,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1509 29),Z6996,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R u120 (R Z2888 u119 119) 120) u128 128),(R Z4422 u91 91)⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z5546 u87 87),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨Z1950,(R Z7688 u92 92),Z1950,Z1950⟩,Z3326,(R Z4771 u79 79)⟩,⟨⟨Z934,(R Z5708 u96 96),Z934,Z934⟩,(R u108 (R u76 Z2284 76) 108),Z3613,(R (R Z5062 u79 79) u96 96)⟩,⟨⟨(R Z1169 u31 31),(R Z6740 u68 68),(R Z1169 u31 31),(R Z1169 u31 31)⟩,(R u49 Z2527 49),(R Z4002 u91 91),(R Z5219 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5438,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1756,(R Z7312 u75 75),Z1756,Z1756⟩,Z2985,(R Z4507 u91 91)⟩,⟨⟨(R u80 Z387 80),(R Z5593 u91 91),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z2043,Z7742,Z2043,Z2043⟩,Z3412,Z4807⟩,⟨⟨Z995,(R Z5740 u96 96),Z995,Z995⟩,(R u109 Z2315 109),Z3710,Z5096⟩,⟨⟨(R u120 Z1243 120),(R Z6806 u68 68),(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u49 Z2578 49),Z4131,(R (R Z5258 u79 79) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5467,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1819,Z7496,Z1819,Z1819⟩,(R u127 (R u123 Z3042 123) 127),Z4569⟩,⟨⟨(R Z694 u16 16),Z5632,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u109 Z2116 109),Z3465,(R Z4839 u91 91)⟩,⟨⟨Z1012,Z5797,Z1012,Z1012⟩,(R u109 Z2358 109),Z3762,(R Z5138 u96 96)⟩,⟨⟨(R (R (R Z1359 u74 74) u92 92) u94 94),(R Z6839 u68 68),(R (R (R Z1359 u74 74) u92 92) u94 94),(R (R (R Z1359 u74 74) u92 92) u94 94)⟩,(R u120 Z2660 120),(R Z4235 u79 79),(R Z5295 u79 79)⟩⟩,⟨⟨⟨Z287,(R Z5518 u87 87),Z287,Z287⟩,⟨Z1871,Z7572,Z1871,Z1871⟩,Z3183,Z4687⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5661 u91 91) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z2212 u44 44) u59 59),Z3539,Z4869⟩,⟨⟨Z1118,Z5855,Z1118,Z1118⟩,(R u49 Z2497 49),Z3873,Z5175⟩,⟨⟨Z1426,Z6889,Z1426,Z1426⟩,(R u120 Z2764 120),(R Z4314 u87 87),(R Z5340 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5406,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7082,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u123 (R u113 Z2921 113) 123),Z4449⟩,⟨⟨Z357,(R Z5556 u87 87),Z357,Z357⟩,⟨Z1971,(R Z7694 u92 92),Z1971,Z1971⟩,Z3339,(R Z4779 u79 79)⟩,⟨⟨Z959,(R Z5714 u96 96),Z959,Z959⟩,(R u108 Z2289 108),Z3619,(R Z5070 u79 79)⟩,⟨⟨Z1202,(R (R (R Z6768 u68 68) u75 75) u92 92),Z1202,Z1202⟩,(R u49 Z2531 49),Z4021,(R (R Z5232 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5445 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1762,(R (R Z7350 u75 75) u92 92),Z1762,Z1762⟩,Z2990,(R Z4519 u96 96)⟩,⟨⟨(R u1 Z408 1),(R Z5599 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z7759 u119 119),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z3422,(R Z4816 u87 87)⟩,⟨⟨Z999,(R Z5750 u96 96),Z999,Z999⟩,(R u45 Z2330 45),Z3718,(R (R Z5104 u87 87) u96 96)⟩,⟨⟨(R u29 Z1266 29),(R (R Z6818 u68 68) u92 92),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u123 (R u113 Z2603 113) 123),Z4163,(R (R Z5263 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5476,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1825,(R Z7514 u92 92),Z1825,Z1825⟩,(R u64 Z3065 64),Z4599⟩,⟨⟨(R (R Z745 u16 16) u31 31),Z5638,(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,Z2136,Z3495,(R Z4846 u91 91)⟩,⟨⟨(R Z1038 u68 68),Z5804,(R Z1038 u68 68),(R Z1038 u68 68)⟩,(R u109 Z2363 109),Z3793,(R Z5143 u96 96)⟩,⟨⟨Z1374,(R Z6845 u68 68),Z1374,Z1374⟩,(R u120 Z2667 120),(R Z4247 u79 79),(R Z5301 u79 79)⟩⟩,⟨⟨⟨Z294,(R (R Z5525 u87 87) u91 91),Z294,Z294⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7607,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4702⟩,⟨⟨Z894,(R Z5669 u91 91),Z894,Z894⟩,(R u108 Z2217 108),Z3564,Z4874⟩,⟨⟨Z1133,(R Z6357 u92 92),Z1133,Z1133⟩,(R u113 Z2508 113),Z3878,Z5181⟩,⟨⟨(R u29 Z1469 29),(R Z6909 u74 74),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u120 Z2774 120),Z4350,Z5349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5420 u87 87) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7110,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2959,(R (R Z4471 u91 91) u96 96)⟩,⟨⟨Z365,(R Z5570 u87 87),Z365,Z365⟩,⟨Z1976,(R Z7706 u92 92),Z1976,Z1976⟩,Z3359,(R Z4785 u87 87)⟩,⟨⟨(R Z985 u87 87),(R Z5720 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u45 Z2300 45),Z3642,Z5085⟩,⟨⟨Z1207,(R (R Z6773 u68 68) u75 75),Z1207,Z1207⟩,(R u113 Z2552 113),Z4030,(R Z5242 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5454 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1788 u39 39),(R Z7362 u75 75),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2995,(R Z4534 u96 96)⟩,⟨⟨(R Z483 u12 12),(R Z5605 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u103 Z2065 103),Z7782,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3454,(R Z4826 u91 91)⟩,⟨⟨Z1003,Z5759,Z1003,Z1003⟩,(R u45 Z2334 45),Z3733,(R Z5116 u96 96)⟩,⟨⟨Z1327,(R Z6823 u68 68),Z1327,Z1327⟩,(R u123 (R u113 Z2616 113) 123),Z4183,(R Z5274 u79 79)⟩⟩,⟨⟨⟨Z262,Z5494,Z262,Z262⟩,⟨Z1834,Z7523,Z1834,Z1834⟩,(R u123 (R u108 Z3081 108) 123),Z4651⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z5645,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,(R Z2159 u44 44),Z3505,(R Z4853 u96 96)⟩,⟨⟨(R u29 Z1044 29),Z5814,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2386 45),Z3825,Z5151⟩,⟨⟨(R (R Z1385 u31 31) u59 59),(R Z6853 u68 68),(R (R Z1385 u31 31) u59 59),(R (R Z1385 u31 31) u59 59)⟩,Z2678,(R Z4266 u91 91),(R Z5313 u87 87)⟩⟩,⟨⟨⟨Z299,(R (R Z5532 u87 87) u96 96),Z299,Z299⟩,⟨Z1936,(R Z7637 u92 92),Z1936,Z1936⟩,(R u64 Z3280 64),Z4753⟩,⟨⟨Z924,(R Z5678 u91 91),Z924,Z924⟩,(R u108 (R u76 Z2272 76) 108),Z3574,Z4887⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z6720 u68 68) u92 92),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,(R u113 Z2514 113),Z3978,(R (R Z5197 u79 79) u96 96)⟩,⟨⟨(R u29 Z1501 29),(R Z6971 u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2780,(R (R Z4378 u87 87) u96 96),(R Z5363 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5371 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1506 29),(R Z6986 u92 92),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u120 Z2882 120),(R Z4410 u87 87)⟩,⟨⟨(R Z323 u39 39),(R (R Z5539 u87 87) u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1947,Z7649,Z1947,Z1947⟩,Z3321,Z4765⟩,⟨⟨Z931,(R Z5699 u91 91),Z931,Z931⟩,(R u108 (R u76 Z2281 76) 108),Z3591,Z4896⟩,⟨⟨Z1155,(R Z6735 u68 68),Z1155,Z1155⟩,Z2522,Z3991,(R Z5213 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5426 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1723,(R Z7207 u74 74),Z1723,Z1723⟩,Z2979,(R Z4496 u91 91)⟩,⟨⟨(R Z377 u16 16),(R Z5579 u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z7735,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,Z3394,Z4803⟩,⟨⟨Z992,(R Z5735 u96 96),Z992,Z992⟩,(R u45 Z2307 45),Z3674,(R Z5091 u96 96)⟩,⟨⟨Z1218,(R Z6800 u68 68),Z1218,Z1218⟩,(R u113 Z2557 113),Z4043,(R (R Z5253 u79 79) u91 91)⟩⟩,⟨⟨⟨Z160,(R Z5461 u96 96),Z160,Z160⟩,⟨(R u103 Z1810 103),(R Z7490 u92 92),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u127 (R u123 Z3030 123) 127),(R Z4546 u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5620,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u120 Z2075 120),Z3462,Z4835⟩,⟨⟨Z1008,Z5780,Z1008,Z1008⟩,(R u45 Z2339 45),Z3758,(R Z5133 u91 91)⟩,⟨⟨(R (R (R Z1355 u89 89) u92 92) u94 94),(R (R Z6833 u68 68) u92 92),(R (R (R Z1355 u89 89) u92 92) u94 94),(R (R (R Z1355 u89 89) u92 92) u94 94)⟩,Z2652,(R Z4219 u79 79),(R Z5282 u79 79)⟩⟩,⟨⟨⟨Z270,Z5506,Z270,Z270⟩,⟨(R u108 Z1852 108),Z7543,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z3158,Z4676⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5657 u91 91) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2189,Z3531,Z4863⟩,⟨⟨Z1114,Z5845,Z1114,Z1114⟩,(R u108 (R u80 Z2479 80) 108),Z3861,Z5162⟩,⟨⟨Z1420,(R Z6871 u68 68),Z1420,Z1420⟩,Z2754,Z4296,(R Z5333 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5400,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1510 29),Z7011,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R u120 (R Z2890 u119 119) 120) u128 128),(R Z4423 u91 91)⟩,⟨⟨Z353,(R Z5548 u87 87),Z353,Z353⟩,⟨Z1954,(R Z7689 u92 92),Z1954,Z1954⟩,Z3333,(R (R Z4773 u79 79) u96 96)⟩,⟨⟨Z936,(R Z5710 u96 96),Z936,Z936⟩,(R u108 (R u76 Z2286 76) 108),Z3614,(R Z5063 u79 79)⟩,⟨⟨(R Z1170 u31 31),(R Z6743 u68 68),(R Z1170 u31 31),(R Z1170 u31 31)⟩,(R u49 Z2528 49),(R Z4006 u96 96),(R Z5220 u79 79)⟩⟩,⟨⟨⟨Z88,Z5440,Z88,Z88⟩,⟨Z1759,(R (R Z7321 u75 75) u92 92),Z1759,Z1759⟩,Z2987,(R Z4514 u96 96)⟩,⟨⟨(R u80 Z393 80),(R Z5595 u91 91),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z2045,Z7743,Z2045,Z2045⟩,Z3413,Z4808⟩,⟨⟨Z996,(R Z5741 u96 96),Z996,Z996⟩,(R u109 Z2322 109),Z3713,Z5097⟩,⟨⟨(R u120 Z1246 120),(R (R Z6807 u68 68) u92 92),(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R u49 Z2579 49),(R Z4143 u91 91),(R (R Z5259 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5468,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1821,(R Z7501 u92 92),Z1821,Z1821⟩,(R u123 (R Z3049 u91 91) 123),Z4579⟩,⟨⟨(R Z695 u16 16),Z5633,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u109 Z2122 109),Z3467,(R Z4840 u91 91)⟩,⟨⟨Z1022,Z5799,Z1022,Z1022⟩,(R u109 Z2360 109),Z3763,(R Z5139 u96 96)⟩,⟨⟨Z1362,(R Z6840 u68 68),Z1362,Z1362⟩,(R u120 Z2661 120),(R Z4236 u79 79),(R Z5296 u79 79)⟩⟩,⟨⟨⟨Z289,(R Z5519 u87 87),Z289,Z289⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7582 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R (R Z3205 u125 125) u128 128),Z4698⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5663 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z2213 u44 44) u59 59),Z3540,Z4870⟩,⟨⟨Z1119,Z5860,Z1119,Z1119⟩,(R u49 Z2505 49),Z3874,Z5176⟩,⟨⟨Z1428,(R Z6890 u92 92),Z1428,Z1428⟩,(R u120 Z2771 120),(R Z4326 u96 96),(R Z5341 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5409,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7087,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u123 (R u113 Z2933 113) 123),Z4450⟩,⟨⟨Z359,(R Z5557 u87 87),Z359,Z359⟩,⟨Z1972,(R Z7697 u92 92),Z1972,Z1972⟩,Z3351,(R Z4781 u79 79)⟩,⟨⟨Z960,(R Z5715 u96 96),Z960,Z960⟩,(R u45 Z2297 45),Z3620,(R Z5071 u79 79)⟩,⟨⟨Z1203,(R (R Z6769 u68 68) u75 75),Z1203,Z1203⟩,(R u113 Z2549 113),Z4023,(R (R Z5233 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5449 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1763,(R Z7353 u75 75),Z1763,Z1763⟩,Z2991,(R Z4527 u96 96)⟩,⟨⟨(R (R (R (R Z455 u74 74) u75 75) u77 77) u89 89),(R Z5601 u96 96),(R (R (R (R Z455 u74 74) u75 75) u77 77) u89 89),(R (R (R (R Z455 u74 74) u75 75) u77 77) u89 89)⟩,⟨(R u103 Z2060 103),Z7770,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3427,(R Z4820 u87 87)⟩,⟨⟨Z1000,Z5754,Z1000,Z1000⟩,(R u45 Z2331 45),Z3719,(R Z5109 u87 87)⟩,⟨⟨Z1307,(R Z6819 u68 68),Z1307,Z1307⟩,(R u113 Z2604 113),Z4167,(R (R Z5265 u79 79) u96 96)⟩⟩,⟨⟨⟨Z247,Z5478,Z247,Z247⟩,⟨Z1828,(R Z7516 u92 92),Z1828,Z1828⟩,Z3067,Z4603⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z5640,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,Z2156,Z3498,(R Z4847 u91 91)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5805,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,(R u109 Z2364 109),Z3800,(R Z5145 u96 96)⟩,⟨⟨(R Z1381 u31 31),(R Z6848 u68 68),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R u120 Z2671 120),Z4254,(R Z5304 u79 79)⟩⟩,⟨⟨⟨Z295,(R (R Z5527 u87 87) u91 91),Z295,Z295⟩,⟨Z1924,Z7609,Z1924,Z1924⟩,(R (R Z3209 u94 94) u125 125),Z4703⟩,⟨⟨Z907,(R Z5670 u91 91),Z907,Z907⟩,(R u123 (R u108 Z2223 108) 123),Z3566,Z4883⟩,⟨⟨Z1134,(R Z6359 u92 92),Z1134,Z1134⟩,(R u113 Z2510 113),Z3879,Z5184⟩,⟨⟨(R u29 Z1470 29),(R Z6948 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u120 Z2775 120),Z4351,Z5350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5421 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7120 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2962,(R Z4479 u91 91)⟩,⟨⟨Z366,(R Z5572 u87 87),Z366,Z366⟩,⟨(R u103 Z2016 103),(R Z7707 u92 92),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3373,(R Z4788 u96 96)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5722 u96 96),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,(R u45 Z2302 45),Z3651,Z5086⟩,⟨⟨Z1209,(R Z6793 u68 68),Z1209,Z1209⟩,(R u113 Z2553 113),Z4031,(R Z5244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5455 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1789,(R Z7364 u75 75),Z1789,Z1789⟩,Z2996,(R Z4535 u96 96)⟩,⟨⟨Z531,(R Z5606 u96 96),Z531,Z531⟩,⟨(R u120 (R u103 Z2066 103) 120),Z7784,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,Z3455,(R Z4827 u96 96)⟩,⟨⟨Z1004,Z5769,Z1004,Z1004⟩,(R u45 Z2335 45),Z3735,Z5122⟩,⟨⟨Z1328,(R Z6826 u68 68),Z1328,Z1328⟩,(R u113 Z2617 113),(R Z4190 u79 79),(R Z5275 u79 79)⟩⟩,⟨⟨⟨Z263,Z5496,Z263,Z263⟩,⟨Z1837,Z7531,Z1837,Z1837⟩,(R u123 (R u108 Z3086 108) 123),Z4655⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5650,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,Z2161,Z3506,(R Z4854 u96 96)⟩,⟨⟨(R u29 Z1057 29),Z5838,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u45 Z2395 45),Z3830,Z5152⟩,⟨⟨Z1414,(R Z6857 u68 68),Z1414,Z1414⟩,(R u49 Z2682 49),(R Z4270 u96 96),(R Z5316 u96 96)⟩⟩,⟨⟨⟨Z300,(R (R Z5533 u87 87) u96 96),Z300,Z300⟩,⟨Z1937,(R Z7640 u92 92),Z1937,Z1937⟩,(R u64 Z3283 64),(R Z4757 u96 96)⟩,⟨⟨Z926,(R Z5688 u91 91),Z926,Z926⟩,(R u108 (R u76 Z2275 76) 108),Z3575,Z4889⟩,⟨⟨(R Z1144 u85 85),(R Z6723 u68 68),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u113 Z2515 113),Z3979,(R Z5203 u79 79)⟩,⟨⟨(R u29 Z1502 29),Z6974,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2785,(R (R Z4379 u87 87) u96 96),(R Z5366 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5377,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1507 29),(R Z6989 u92 92),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u120 Z2885 120),(R Z4411 u87 87)⟩,⟨⟨(R u103 Z330 103),(R (R Z5540 u87 87) u96 96),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1948,Z7652,Z1948,Z1948⟩,Z3323,(R Z4769 u79 79)⟩,⟨⟨Z932,(R Z5700 u91 91),Z932,Z932⟩,(R u108 Z2282 108),Z3593,Z4901⟩,⟨⟨Z1161,(R Z6736 u68 68),Z1161,Z1161⟩,(R u49 Z2525 49),(R Z3995 u87 87),(R Z5216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5428 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1736,(R Z7252 u74 74),Z1736,Z1736⟩,Z2983,(R Z4503 u91 91)⟩,⟨⟨(R Z378 u16 16),(R Z5584 u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z2030,Z7736,Z2030,Z2030⟩,Z3395,Z4804⟩,⟨⟨Z993,(R Z5736 u96 96),Z993,Z993⟩,(R u45 Z2308 45),Z3675,Z5093⟩,⟨⟨Z1239,(R Z6801 u68 68),Z1239,Z1239⟩,(R u113 Z2558 113),(R Z4123 u79 79),(R (R Z5255 u79 79) u91 91)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5462 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1815,Z7493,Z1815,Z1815⟩,(R u127 (R u123 Z3031 123) 127),(R Z4547 u96 96)⟩,⟨⟨Z671,Z5622,Z671,Z671⟩,(R u45 Z2084 45),Z3463,Z4836⟩,⟨⟨Z1009,Z5781,Z1009,Z1009⟩,(R u109 Z2356 109),Z3759,(R Z5135 u91 91)⟩,⟨⟨(R (R (R (R Z1356 u74 74) u89 89) u92 92) u94 94),(R (R Z6834 u68 68) u92 92),(R (R (R (R Z1356 u74 74) u89 89) u92 92) u94 94),(R (R (R (R Z1356 u74 74) u89 89) u92 92) u94 94)⟩,(R Z2654 u56 56),(R Z4227 u79 79),(R Z5283 u79 79)⟩⟩,⟨⟨⟨Z277,(R (R Z5510 u87 87) u96 96),Z277,Z277⟩,⟨(R u108 Z1858 108),Z7552,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u64 Z3169 64),Z4683⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5658 u91 91) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z2210 u44 44) u59 59),Z3533,Z4865⟩,⟨⟨Z1116,Z5850,Z1116,Z1116⟩,(R u49 Z2490 49),Z3866,Z5163⟩,⟨⟨Z1422,(R (R Z6874 u68 68) u119 119),Z1422,Z1422⟩,(R u120 Z2762 120),Z4302,(R Z5334 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5401,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u64 Z1624 64),Z7013,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R (R u120 (R Z2891 u119 119) 120) u128 128),(R Z4426 u96 96)⟩,⟨⟨Z354,(R Z5549 u87 87),Z354,Z354⟩,⟨Z1967,(R Z7691 u92 92),Z1967,Z1967⟩,Z3335,(R Z4774 u79 79)⟩,⟨⟨Z941,(R Z5711 u96 96),Z941,Z941⟩,(R u108 (R u76 Z2287 76) 108),Z3615,(R Z5067 u79 79)⟩,⟨⟨(R Z1173 u31 31),(R Z6745 u68 68),(R Z1173 u31 31),(R Z1173 u31 31)⟩,(R u49 Z2529 49),(R Z4007 u96 96),(R (R (R Z5224 u79 79) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5441,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1760,(R (R Z7332 u75 75) u92 92),Z1760,Z1760⟩,Z2988,(R Z4515 u96 96)⟩,⟨⟨(R u80 Z399 80),(R Z5596 u91 91),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z2048,Z7745,Z2048,Z2048⟩,Z3417,Z4810⟩,⟨⟨Z997,(R Z5744 u96 96),Z997,Z997⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3715,Z5099⟩,⟨⟨(R (R Z1248 u87 87) u96 96),(R Z6812 u68 68),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u49 Z2588 49),(R Z4147 u96 96),(R (R Z5261 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5471,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1822,Z7504,Z1822,Z1822⟩,Z3052,Z4583⟩,⟨⟨Z696,Z5635,Z696,Z696⟩,(R u109 Z2128 109),Z3488,(R Z4843 u91 91)⟩,⟨⟨Z1028,Z5800,Z1028,Z1028⟩,(R u109 Z2361 109),Z3764,(R Z5141 u96 96)⟩,⟨⟨Z1363,(R Z6842 u68 68),Z1363,Z1363⟩,(R u120 Z2665 120),(R Z4243 u79 79),(R Z5298 u79 79)⟩⟩,⟨⟨⟨Z291,(R (R (R Z5521 u87 87) u91 91) u96 96),Z291,Z291⟩,⟨(R u109 Z1905 109),(R Z7585 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R (R Z3206 u94 94) u125 125) u128 128),Z4699⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5666 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z2214 u44 44) u59 59),Z3542,Z4871⟩,⟨⟨Z1120,Z5866,Z1120,Z1120⟩,(R u113 Z2506 113),Z3875,Z5178⟩,⟨⟨Z1431,Z6893,Z1431,Z1431⟩,(R u120 Z2772 120),(R Z4327 u96 96),Z5345⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5410,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7096 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2946,Z4451⟩,⟨⟨Z360,(R Z5567 u87 87),Z360,Z360⟩,⟨Z1973,(R Z7699 u92 92),Z1973,Z1973⟩,Z3352,(R Z4782 u79 79)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5718 u96 96),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,(R u45 Z2298 45),Z3633,(R Z5077 u96 96)⟩,⟨⟨Z1204,(R (R Z6770 u68 68) u75 75),Z1204,Z1204⟩,(R u113 Z2550 113),Z4026,(R (R Z5236 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5451 u91 91),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1765,(R Z7354 u75 75),Z1765,Z1765⟩,Z2993,(R Z4531 u96 96)⟩,⟨⟨Z478,(R Z5602 u96 96),Z478,Z478⟩,⟨(R u120 (R u103 Z2062 103) 120),Z7771,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z3451,(R Z4821 u87 87)⟩,⟨⟨Z1001,Z5756,Z1001,Z1001⟩,(R u45 Z2332 45),Z3722,(R Z5110 u87 87)⟩,⟨⟨Z1316,(R Z6820 u68 68),Z1316,Z1316⟩,(R u113 Z2605 113),Z4171,(R (R Z5266 u79 79) u96 96)⟩⟩,⟨⟨⟨Z249,Z5489,Z249,Z249⟩,⟨Z1830,(R Z7517 u92 92),Z1830,Z1830⟩,(R u64 Z3070 64),Z4611⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5641,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,(R Z2157 u44 44),Z3500,(R Z4849 u96 96)⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z5808,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,(R u109 Z2365 109),Z3821,(R Z5146 u96 96)⟩,⟨⟨(R (R Z1382 u31 31) u59 59),(R Z6850 u68 68),(R (R Z1382 u31 31) u59 59),(R (R Z1382 u31 31) u59 59)⟩,(R u120 Z2672 120),(R Z4258 u87 87),(R Z5305 u79 79)⟩⟩,⟨⟨⟨Z296,(R (R Z5529 u87 87) u91 91),Z296,Z296⟩,⟨Z1927,Z7618,Z1927,Z1927⟩,(R u64 Z3276 64),Z4722⟩,⟨⟨Z920,(R Z5675 u91 91),Z920,Z920⟩,(R u123 Z2229 123),Z3569,Z4884⟩,⟨⟨Z1140,(R Z6713 u68 68),Z1140,Z1140⟩,(R u113 Z2511 113),Z3881,Z5185⟩,⟨⟨(R u29 Z1477 29),Z6951,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 Z2776 120),Z4358,(R (R Z5352 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5422 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2965,(R Z4487 u91 91)⟩,⟨⟨Z369,(R Z5574 u87 87),Z369,Z369⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R Z7709 u92 92),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,Z3385,Z4794⟩,⟨⟨Z989,(R Z5723 u96 96),Z989,Z989⟩,(R u45 Z2303 45),Z3654,(R Z5088 u87 87)⟩,⟨⟨Z1212,(R Z6794 u68 68),Z1212,Z1212⟩,(R u113 Z2554 113),Z4038,(R Z5245 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5457 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u103 Z1796 103),(R Z7371 u75 75),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2997,(R Z4536 u96 96)⟩,⟨⟨(R Z533 u12 12),Z5612,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u120 Z2068 120),Z7803,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3456,Z4831⟩,⟨⟨Z1005,Z5772,Z1005,Z1005⟩,(R u45 Z2336 45),Z3737,Z5124⟩,⟨⟨Z1329,(R (R Z6829 u68 68) u92 92),Z1329,Z1329⟩,Z2628,(R Z4203 u79 79),(R Z5278 u79 79)⟩⟩,⟨⟨⟨Z266,Z5497,Z266,Z266⟩,⟨(R Z1839 u44 44),Z7540,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u108 Z3092 108),Z4663⟩,⟨⟨(R u80 Z818 80),(R (R Z5653 u91 91) u96 96),(R u80 Z818 80),(R u80 Z818 80)⟩,(R u108 Z2164 108),Z3510,(R Z4856 u96 96)⟩,⟨⟨Z1096,Z5840,Z1096,Z1096⟩,Z2435,Z3837,Z5158⟩,⟨⟨Z1415,(R Z6858 u68 68),Z1415,Z1415⟩,(R u113 Z2713 113),Z4278,Z5322⟩⟩,⟨⟨⟨Z308,(R (R Z5535 u87 87) u96 96),Z308,Z308⟩,⟨Z1940,Z7643,Z1940,Z1940⟩,(R u64 (R (R Z3285 u56 56) u63 63) 64),Z4761⟩,⟨⟨Z927,(R Z5693 u91 91),Z927,Z927⟩,(R u108 (R u76 Z2277 76) 108),Z3578,Z4891⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R Z6726 u68 68),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,(R u113 Z2517 113),(R Z3982 u79 79),(R Z5206 u79 79)⟩,⟨⟨(R u29 Z1503 29),Z6979,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z4402 u87 87),(R Z5367 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16926 ok16926)
