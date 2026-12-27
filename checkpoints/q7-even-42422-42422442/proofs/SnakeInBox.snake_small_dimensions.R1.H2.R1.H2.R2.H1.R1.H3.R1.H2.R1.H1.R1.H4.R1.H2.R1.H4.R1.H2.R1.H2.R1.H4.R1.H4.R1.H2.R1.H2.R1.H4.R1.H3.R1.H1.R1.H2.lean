import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s39008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150688575524852891828) (lf 8707800028486463782924) (lf 57349)) (node (lf 123158188490896) (lf 3342703) (lf 123158188490896) (lf 123158188490896)) (node (lf 4362592287) (lf 7896071241543333707806) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 792718756098211854) (lf 6510321693) (lf 6510321693))) (node (node (lf 9195012228) (lf 136905641107641) (lf 7969786163542802956324) (lf 9195012228)) (node (lf 130304812916909) (lf 7822194185559232315408) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352457) (lf 139652339056726) (lf 5973352457) (lf 5973352457)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 3482023) (lf 9002947953457562779696) (lf 6420178585566483398790)) (node (lf 1080969475564863632) (lf 1490998) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7584096337) (lf 9371810779537410097204) (lf 7584096337) (lf 7584096337)) (node (lf 68726792233005) (lf 1071971070926241872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733704834072708) (lf 3424565) (lf 9002983994349209714758) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 131955623329876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 9298240000213807661152) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129722695761) (lf 7305703361494888349704) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1409359877) (lf 140204444672231) (lf 8560172033800502018062) (lf 1409359877)) (node (lf 1026919682631049348) (lf 3416479) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325167) (lf 112161729380396) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 747682760227078164) (lf 16980353181) (lf 16980353181))) (node (node (lf 42333143965709) (lf 2072701) (lf 9002947946860493013028) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 7822284257551779889168) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 7527082324569524437036) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 1098975076504469552) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 3326223) (lf 8707746009480191049784) (lf 79724190736521)) (node (lf 29140480991253) (lf 117659287601196) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933395) (lf 9150449851752004452406) (lf 5704933395) (lf 5704933395)) (node (lf 132507057627309) (lf 1099005862830047336) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782210711) (lf 3195205) (lf 8707908156658962727000) (lf 118209782210711)) (node (lf 136902151184565) (lf 86871887822876) (lf 136902151184565) (lf 136902151184565)) (node (lf 1777753) (lf 698140414741495816) (lf 1777753) (lf 1777753)) (node (lf 132507057856689) (lf 8707745983091911983112) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 11074183301) (lf 9150697582724241866934) (lf 8560181044298291658772) (lf 11074183301)) (node (lf 1035927981531652230) (lf 116557896908816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747289221) (lf 116560312827956) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 891797948437413910) (lf 1826975) (lf 1826975))) (node (node (lf 112711552868493) (lf 1148555359906676926) (lf 7969930279830390702118) (lf 112711552868493)) (node (lf 1450033) (lf 9372062961325334003728) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 9150503889449974857772) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 1130517868833275972) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456905) (lf 3490077) (lf 8781713129760258621496) (lf 11879456905)) (node (lf 9002857885867424759972) (lf 105565196386356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 8855401031261475225664) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13503521126143666995246) (lf 6789032397843495747592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10478020865789331144716) (lf 3359063) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 7084360458003596869660) (lf 1564827) (lf 1564827)) (node (lf 136354006221012) (lf 1130522262853320712) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577880243) (lf 9002983960264349253640) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 66528306077785) (lf 8707745990788493377558) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 7084261372214724771856) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973270597) (lf 123158187999296) (lf 5973270597) (lf 5973270597)) (node (lf 1892581) (lf 1044925283906158628) (lf 1892581) (lf 1892581))) (node (node (lf 25840603750407) (lf 8389533761) (lf 7305793455477668479024) (lf 25840603750407)) (node (lf 11216124835161333661712) (lf 1294366) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040845511) (lf 9371810776238875213870) (lf 16040845511) (lf 16040845511)) (node (lf 1925227) (lf 1044943975603830854) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3260711) (lf 8560262135479863541828) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 139650191573046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 9371900864724097204300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773452463) (lf 7674512142180183867400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140077751713934) (lf 3342691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 95668115193886) (lf 4094009373) (lf 4094009373)) (node (lf 2056413) (lf 792718755963994124) (lf 2056413) (lf 2056413)) (node (lf 139104664576213) (lf 8781316788803793485836) (lf 139104664576213) (lf 139104664576213))))) (node (node (node (node (lf 155655) (lf 69827109511255) (lf 8707836057283482812428) (lf 155655)) (node (lf 1315079681447600132) (lf 3277173) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523341879) (lf 9371810767442782191646) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 891797947900542990) (lf 8389369933) (lf 8389369933))) (node (node (lf 1006739467) (lf 1121531563521802424) (lf 7305793448880598712356) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 7084333429808762830864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1486246156249423882) (lf 136355548954736) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 15638241477) (lf 828759096714264624) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898509) (lf 3227913) (lf 8781623053369664536624) (lf 44531361898509)) (node (lf 7717953587) (lf 1753174) (lf 7717953587) (lf 7717953587)) (node (lf 15101206733) (lf 8855392017465150701620) (lf 15101206733) (lf 15101206733)) (node (lf 110016824881924623227781164) (lf 1107999867945271376) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7822230220957683957892) (lf 3277113) (lf 9003074066341757288518) (lf 7822230220957683957892)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 9372081019704308629600) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129722499121) (lf 9002803816279254106120) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 2483134469) (lf 136905775440055) (lf 9076861011850404134926) (lf 2483134469)) (node (lf 1324114369164197927) (lf 3408255) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11806208975238779568176) (lf 136350985551916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 891797948303196180) (lf 6510338079) (lf 6510338079))) (node (node (lf 80999653353768227677749252) (lf 139104664527069) (lf 9002983975657512042532) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 9298023783451228373008) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 8855247897879028072492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927719) (lf 891813891691561016) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956873) (lf 3490065) (lf 7969885253729721565240) (lf 9731956873)) (node (lf 64324987297813) (lf 139649520484396) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 9298276005921082507318) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 1130534364192292972) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386419851410) (lf 3227975) (lf 8781713156148537688168) (lf 963870386419851410)) (node (lf 136352328261814) (lf 9150296715071022415900) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288983) (lf 1130494775062216712) (lf 6510288983) (lf 6510288983)) (node (lf 1085498367919587504) (lf 7969885227341442498568) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1105927) (lf 8121147509) (lf 6493992586751244533782) (lf 1105927)) (node (lf 11611234443) (lf 138548129792016) (lf 11611234443) (lf 11611234443)) (node (lf 116561924366468) (lf 136351522422836) (lf 116561924366468) (lf 116561924366468)) (node (lf 12986944728738600517712) (lf 1062934734277804054) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552966797) (lf 8523849825) (lf 8781623047872106397734) (lf 112711552966797)) (node (lf 35737416622097) (lf 94568469331996) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854109071898132620) (lf 9298239971626505338924) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121032807) (lf 1130531062973005892) (lf 8121032807) (lf 8121032807))) (node (node (lf 7674638247921714299016) (lf 3440927) (lf 7674737355146901635140) (lf 7674638247921714299016)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771155) (lf 8855446067257749012544) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175194347) (lf 8781280757807751200776) (lf 16175194347) (lf 16175194347))) (node (node (lf 85837127663780156267462668) (lf 3359067) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 9150395794262824747036) (lf 2056371) (lf 2056371)) (node (lf 761939) (lf 1130533257969762312) (lf 761939) (lf 761939)) (node (lf 68727597867093) (lf 8781713103371979554824) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 11208351879) (lf 8121032761) (lf 8560262110191096102934) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 98965710602256) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094343) (lf 116561923440716) (lf 7047094343) (lf 7047094343)) (node (lf 1990887) (lf 792724804284579878) (lf 1990887) (lf 1990887))) (node (node (lf 96216999387275) (lf 8120967233) (lf 8707746005082144538672) (lf 96216999387275)) (node (lf 106114751783057) (lf 100066161770526) (lf 106114751783057) (lf 106114751783057)) (node (lf 999913480043151502) (lf 9298276001523035996206) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906726091) (lf 1071965573368102982) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 3391789) (lf 8707908145663846449220) (lf 46732801187861)) (node (lf 105015777091735) (lf 123158187999296) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834291348) (lf 9371909871923351961676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1974385) (lf 7231862342004387381256) (lf 1974385) (lf 1974385))) (node (node (lf 12953313425) (lf 3260777) (lf 12953313425) (lf 12953313425)) (node (lf 12953559213) (lf 138549069316126) (lf 12953559213) (lf 12953559213)) (node (lf 2056415) (lf 891797947766325260) (lf 2056415) (lf 2056415)) (node (lf 139104933028053) (lf 7674638245168773726220) (lf 139104933028053) (lf 139104933028053))))) (node (node (node (node (lf 1138821) (lf 113039213253971786519593046) (lf 9076861010750892507148) (lf 1138821)) (node (lf 99517413499013) (lf 3252619) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 9298239963929923944478) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 1044920335231418382) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476787339) (lf 1024123) (lf 8781532974780047196196) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 7527082309176361648144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 139654620758136) (lf 1925323) (lf 1925323)) (node (lf 15906676901) (lf 1130512369932877872) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175837705) (lf 3178765) (lf 9076843016143592292400) (lf 26939175837705)) (node (lf 16308936883) (lf 2064508) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 9298122882434240004148) (lf 15101206673) (lf 15101206673)) (node (lf 139104127639757) (lf 1071975468972752984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447049751) (lf 3473723) (lf 9002983999846767853648) (lf 47832447049751)) (node (lf 66524816023605) (lf 131956428636256) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609976533143) (lf 9372081032898448162936) (lf 122609976533143) (lf 122609976533143)) (node (lf 7583965233) (lf 7969822176946659196936) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 4630814725) (lf 135805995245751) (lf 7305739396888977145876) (lf 4630814725)) (node (lf 100617059360903) (lf 86871082516496) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 100067235512366) (lf 12953526449) (lf 12953526449)) (node (lf 15101321431) (lf 1062934734143586324) (lf 15101321431) (lf 15101321431))) (node (node (lf 95117487743115) (lf 1139548160517701820) (lf 8707655927592038826022) (lf 95117487743115)) (node (lf 131403384971407) (lf 9371900831738748370960) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 7896071249239915102252) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927463) (lf 1130522266074546232) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026940559) (lf 3162391) (lf 7969930289725995352120) (lf 14026940559)) (node (lf 134702591025331) (lf 112161863598126) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 9298240007368015970476) (lf 1130538762238869612) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 237595) (lf 3391821) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 131951865233436) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120967257) (lf 1130504670667014152) (lf 8120967257) (lf 8120967257)) (node (lf 1085497268139327664) (lf 9076689871766028861448) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 4764803079) (lf 8121147497) (lf 7231916392896497319958) (lf 4764803079)) (node (lf 1053937981860438154) (lf 6641530507245635469328) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1630279) (lf 116560447045686) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 828752501791981604) (lf 15101272273) (lf 15101272273))) (node (node (lf 7527046286980976582794) (lf 8523817025) (lf 7231952435987167510576) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 105563585773596) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730827) (lf 7084369475098456277038) (lf 16040730827) (lf 16040730827)) (node (lf 136905372803303) (lf 1130534361507938372) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82814444134824463330082835) (lf 3195173) (lf 8781541999571487998020) (lf 82814444134824463330082835)) (node (lf 34638441930775) (lf 139650057355316) (lf 34638441930775) (lf 34638441930775)) (node (lf 134705007239381) (lf 9150666030031676768320) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192058031) (lf 7231763262812585050120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 3473761) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 9150449837458353291292) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778315) (lf 1130537656016338952) (lf 778315) (lf 778315)) (node (lf 112434676557187077582389332) (lf 6493893502061884063756) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 13356032135) (lf 136905775554793) (lf 8781713111068560949270) (lf 13356032135)) (node (lf 130304007577771) (lf 131951059927056) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047012361) (lf 138552156323916) (lf 7047012361) (lf 7047012361)) (node (lf 7315726437) (lf 1130512369261789222) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938927759) (lf 3187075) (lf 7969885249331675054128) (lf 96217938927759)) (node (lf 132504104607917) (lf 117658348077086) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978770662473870) (lf 7822239241346715402292) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023324234301610) (lf 1107994370387132486) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645553156100) (lf 3408175) (lf 9003083072441500418116) (lf 10182981059645553156100)) (node (lf 135802102669463) (lf 139650862661696) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 9298276018015710412876) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946225) (lf 8707601867903835865096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15100780689) (lf 3244397) (lf 15100780689) (lf 15100780689)) (node (lf 12685058205) (lf 7895981169550786134046) (lf 12685058205) (lf 12685058205)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 136905641074869) (lf 8781442889593360089100) (lf 136905641074869) (lf 136905641074869))))) (node (node (node (node (lf 1204363) (lf 113039213253971785714155574) (lf 7674638246268285353998) (lf 1204363)) (node (lf 98967590576260) (lf 3449251) (lf 98967590576260) (lf 98967590576260)) (node (lf 12819292335) (lf 9372080983420424912926) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1071941932995690510) (lf 16980353237) (lf 16980353237))) (node (node (lf 1155085) (lf 2072827) (lf 7969930278730879074340) (lf 1155085)) (node (lf 61026184060967) (lf 9371756716550672252944) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 7822203208151649861676) (lf 42336231399437) (lf 42336231399437)) (node (lf 9003074085041038983332) (lf 1044931880975925296) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035244958226898321416) (lf 3211535) (lf 7305793459875714990136) (lf 10035244958226898321416)) (node (lf 1089971177462849682) (lf 100067101294636) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132505178579089) (lf 9298276004821570879540) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057823949) (lf 1062977065811017832) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10256777044239291965446) (lf 3408193) (lf 9076843033735778336848) (lf 10256777044239291965446)) (node (lf 1405189058732695604) (lf 139654083887216) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 9076798002144061571222) (lf 698136016694919176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192074449) (lf 7305793433487435923464) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221568645) (lf 135805189939383) (lf 7674728321559367811092) (lf 13221568645)) (node (lf 100067236438150) (lf 98965710602256) (lf 100067236438150) (lf 100067236438150)) (node (lf 5167947781) (lf 131953073193006) (lf 5167947781) (lf 5167947781)) (node (lf 1827031) (lf 792716001010737174) (lf 1827031) (lf 1827031))) (node (node (lf 95117487743109) (lf 115457101795695841518534718) (lf 7674728331454972461094) (lf 95117487743109)) (node (lf 8781442908838841073806) (lf 9150666003643397701648) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 9371810775139363586092) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577847527) (lf 1130537659237564472) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697043081) (lf 3375389) (lf 9002947957855609290808) (lf 114908697043081)) (node (lf 134702591025317) (lf 136351119769646) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 8855392024062220468288) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 1130538762373087342) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 3375445) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 7527046286976412385308) (lf 1548443) (lf 1548443)) (node (lf 136904298930391) (lf 1130512367248523272) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577896691) (lf 9002947931467330224136) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617434119) (lf 66528440295481) (lf 9002803823975835500566) (lf 2617434119)) (node (lf 26941055082509) (lf 8855139796094808195088) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 138550679928886) (lf 14430036103) (lf 14430036103)) (node (lf 876647) (lf 1130512369127571492) (lf 876647) (lf 876647))) (node (node (lf 25839664226315) (lf 8389599345) (lf 8560118009296671146032) (lf 25839664226315)) (node (lf 11216124835161333678124) (lf 131951865233436) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040730767) (lf 9371765740242601426990) (lf 16040730767) (lf 16040730767)) (node (lf 131957033582820) (lf 936857584546742342) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 12013723795) (lf 3326245) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 30239992635415) (lf 117659958689846) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 9372062987713613070400) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114718443) (lf 8559928836122088685576) (lf 17114718443) (lf 17114718443))) (node (node (lf 10551960982613777399822) (lf 3195235) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140541) (lf 9298077833243826683932) (lf 8389140541) (lf 8389140541)) (node (lf 104576584825608356753915930) (lf 698139315498287116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434676557187076642734132) (lf 6493920523659648335884) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1188959098322862084) (lf 136905775456441) (lf 8707610890496253411364) (lf 1188959098322862084)) (node (lf 103915728511141) (lf 6641602564839673528336) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047159877) (lf 138552693194836) (lf 7047159877) (lf 7047159877)) (node (lf 7852630117) (lf 1044926383417786406) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 3293443) (lf 7969930285327948841008) (lf 11745222795)) (node (lf 1080969475564880044) (lf 139648580960286) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5436448785) (lf 7822284277342989189172) (lf 5436448785) (lf 5436448785)) (node (lf 59930564993069) (lf 1044949473161969744) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516339626117) (lf 3211569) (lf 9002947965552190685254) (lf 99516339626117)) (node (lf 135802505322647) (lf 136353133035596) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211025) (lf 8560036922513145774088) (lf 7584211025) (lf 7584211025))) (node (node (lf 123155906789520) (lf 3211631) (lf 123155906789520) (lf 123155906789520)) (node (lf 16980091037) (lf 7822230222052832739358) (lf 16980091037) (lf 16980091037)) (node (lf 1810525) (lf 698139315632504846) (lf 1810525) (lf 1810525)) (node (lf 134705544077493) (lf 8707745985290935238668) (lf 134705544077493) (lf 134705544077493)))))) (node (node (node (node (node (lf 90117) (lf 9298262528114529304756) (lf 8781587004781436207116) (lf 90117)) (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 8855301933377975222302) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 828747553117241358) (lf 6241820749) (lf 6241820749))) (node (node (lf 9664798854) (lf 136904835801273) (lf 8707655926492527198244) (lf 9664798854)) (node (lf 130304007577741) (lf 8855211853688846254096) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094281) (lf 131956428636256) (lf 7047094281) (lf 7047094281)) (node (lf 6778560549) (lf 1130534359494672422) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 3514795) (lf 9076734929752535203888) (lf 1187857)) (node (lf 1466419) (lf 1572928) (lf 1466419) (lf 1466419)) (node (lf 6510223377) (lf 7822338320538517733428) (lf 6510223377) (lf 6510223377)) (node (lf 110016824881924623630630956) (lf 1130534362313244752) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954848892909928580) (lf 3424567) (lf 8707908146763358076998) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 136353669906516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 9372026976508780085344) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695729) (lf 7674638242969750470664) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483101701) (lf 140204444672215) (lf 8560181040999756775438) (lf 2483101701)) (node (lf 1368103) (lf 3539325) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 116559775957036) (lf 17114325151) (lf 17114325151)) (node (lf 1826911) (lf 792718756500865044) (lf 1826911) (lf 1826911))) (node (node (lf 42334217707533) (lf 8389566573) (lf 9076734923155465437220) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 8265006115321614434320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 7822230229749414133804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274535) (lf 1107982275759226928) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956877) (lf 3375377) (lf 8781532985775163473976) (lf 9731956877)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 9371810780636921724982) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782145159) (lf 3227973) (lf 9003074076237361938520) (lf 118209782145159)) (node (lf 105565532897460) (lf 6641539521041959993372) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 1130485978969063432) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057660081) (lf 9002893888271801679880) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 13221666949) (lf 9372063017957162926262) (lf 8560226080294565445652) (lf 13221666949)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 117659824472116) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587295) (lf 936833944711200790) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 9408965512754617893054) (lf 8707800042780114944038) (lf 95118293049477)) (node (lf 35737416622125) (lf 9372080975723843518480) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 9298077842039919706156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15503777959) (lf 972885282054144068) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940553) (lf 3522845) (lf 9003074058645175894072) (lf 14026940553)) (node (lf 9002857885867424759956) (lf 112162266251316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 9150548936441364922432) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503584177088541573166) (lf 7231754255613330292744) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10478164980977407000588) (lf 3424599) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 7527082315773431414812) (lf 2056383) (lf 2056383)) (node (lf 136354476007638) (lf 1044920334828765192) (lf 136354476007638) (lf 136354476007638)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208302727) (lf 66528306077753) (lf 7969930271034297679894) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 9371657637358869921808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047012421) (lf 136352327729216) (lf 7047012421) (lf 7047012421)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349))) (node (node (lf 81604190059559036492267526) (lf 8389402689) (lf 7674728336952530599984) (lf 81604190059559036492267526)) (node (lf 106114751783085) (lf 94568603549726) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907023) (lf 7896125293534955274286) (lf 14966907023) (lf 14966907023)) (node (lf 7449976939) (lf 1130531063107223622) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 3309863) (lf 8707836088069808390212) (lf 29139004465171)) (node (lf 101717107957927) (lf 112163071557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 8855401037858544992332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16040911023) (lf 8559955857719852957704) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671595665) (lf 3178857) (lf 10671595665) (lf 10671595665)) (node (lf 8389107757) (lf 98966650126366) (lf 8389107757) (lf 8389107757)) (node (lf 1810587) (lf 828747552983023628) (lf 1810587) (lf 1810587)) (node (lf 139104664576181) (lf 7674584201973245181964) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 155659) (lf 69827109511223) (lf 9002983962463372509196) (lf 155659)) (node (lf 1315106070263595045) (lf 3342709) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4228243487) (lf 7896125284738862252062) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 936833944174329870) (lf 6241755165) (lf 6241755165))) (node (node (lf 9597722763) (lf 9187586568371679461560) (lf 7674728330355460833316) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 7895990169053459496976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 138554572243056) (lf 1679563) (lf 1679563)) (node (lf 15638241445) (lf 882802294390292528) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854089) (lf 3260681) (lf 9002983982254581809200) (lf 26939175854089)) (node (lf 3691405331) (lf 1835104) (lf 3691405331) (lf 3691405331)) (node (lf 16174948557) (lf 9150539922645040398388) (lf 16174948557) (lf 16174948557)) (node (lf 139104396091627) (lf 1044953871208480856) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087519248516) (lf 3309881) (lf 9076861042636729712710) (lf 954862087519248516)) (node (lf 35737953558581) (lf 136353804124246) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 9298276037806919712880) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584161873) (lf 7231952413996934955016) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630618117) (lf 136905775308983) (lf 7674584206371291693076) (lf 4630618117)) (node (lf 1324114368627269638) (lf 3506559) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12953575609) (lf 138550008840236) (lf 12953575609) (lf 12953575609)) (node (lf 8523604055) (lf 936833944576983060) (lf 8523604055) (lf 8523604055))) (node (node (lf 81000833945388945089052676) (lf 1139548161054703836) (lf 8781713118765142343716) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 9371810759746200797200) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 9150395803058917769260) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986798663) (lf 1130512370469748792) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 3358995) (lf 8560181064089500958776) (lf 97316511015049)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 9372062982216054931510) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 1099008061853302892) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870385950048390) (lf 3260743) (lf 9076861061328427384936) (lf 963870385950048390)) (node (lf 136352328261812) (lf 94568469331996) (lf 136352328261812) (lf 136352328261812)) (node (lf 66526963769431) (lf 792718755695558664) (lf 66526963769431) (lf 66526963769431)) (node (lf 8892402629997261095088) (lf 8560181037701221892104) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1006706695) (lf 66528440393833) (lf 7674584207470803320854) (lf 1006706695)) (node (lf 15772000427) (lf 139647641436176) (lf 15772000427) (lf 15772000427)) (node (lf 125358017388676) (lf 138550545711156) (lf 125358017388676) (lf 125358017388676)) (node (lf 15101321433) (lf 1071941933532561430) (lf 15101321433) (lf 15101321433))) (node (node (lf 6346382602072256233604) (lf 8523849793) (lf 8781713119864653971494) (lf 6346382602072256233604)) (node (lf 62126769446959) (lf 95667980976156) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854107422429315212) (lf 9372026947921477763116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584161893) (lf 1062957274601717828) (lf 7584161893) (lf 7584161893))) (node (node (lf 1204243) (lf 3473695) (lf 7969885260326791331908) (lf 1204243)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 9150593972437638709312) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192090799) (lf 9002641686692668473352) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537312397) (lf 3318163) (lf 10537312397) (lf 10537312397)) (node (lf 1400987) (lf 9371756723147742019612) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 1071941932593037320) (lf 761931) (lf 761931)) (node (lf 68727597867061) (lf 9003074032256896827400) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 13355835527) (lf 8120901689) (lf 8707836062781040951318) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 105562780467216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436399625) (lf 123158993305676) (lf 5436399625) (lf 5436399625)) (node (lf 1990891) (lf 882796796832153638) (lf 1990891) (lf 1990891))) (node (node (lf 9731956875) (lf 7584096321) (lf 8781532981377116962864) (lf 9731956875)) (node (lf 132504104607919) (lf 105563719991326) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071971074081079438) (lf 9372062977818008420398) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906726059) (lf 1130534361642156102) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836931262867980292) (lf 3457325) (lf 9076843027138708570180) (lf 10182836931262867980292)) (node (lf 135802505339063) (lf 131954281152576) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 9150666036628746534988) (lf 1761367) (lf 1761367)) (node (lf 62129856946281) (lf 7305649318299359805448) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15100797073) (lf 3342697) (lf 15100797073) (lf 15100797073)) (node (lf 12953559197) (lf 139648580960286) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 936833944040112140) (lf 1826971) (lf 1826971)) (node (lf 139104933028021) (lf 7969786150348663422988) (lf 139104933028021) (lf 139104933028021))))) (node (node (node (node (lf 1204357) (lf 113039213253971786519593014) (lf 7674521152677973508110) (lf 1204357)) (node (lf 125906229502117) (lf 3277175) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 9372026940224896368670) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 1130531059349127182) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624270987) (lf 1040507) (lf 7674737337554715590692) (lf 13624270987)) (node (lf 1433647) (lf 8855247882485865283600) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 139654889193596) (lf 1663115) (lf 1663115)) (node (lf 16443547845) (lf 936845489918836784) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361882121) (lf 3195149) (lf 8781713125362212110384) (lf 44531361882121)) (node (lf 12282388627) (lf 2080894) (lf 12282388627) (lf 12282388627)) (node (lf 16174948497) (lf 9150666023434607001652) (lf 16174948497) (lf 16174948497)) (node (lf 139104127639725) (lf 1130534362850115672) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256632915856606773254) (lf 3506491) (lf 8707908152260916215888) (lf 10256632915856606773254)) (node (lf 11511308769138242404404) (lf 138553498501216) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 135804116066455) (lf 85221278965768) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107241) (lf 8560117987306438590472) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 9463472261) (lf 140204310323415) (lf 7674674278363839266836) (lf 9463472261)) (node (lf 127005875364007) (lf 1179664) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 105564793733166) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843423) (lf 1071941933398343700) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787531) (lf 9335178535360133824700) (lf 8781442903887011250214) (lf 112709673787531)) (node (lf 131403384938639) (lf 9150548910053085855760) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 8855301941074556616748) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577798375) (lf 1044936279022436408) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559503) (lf 3277079) (lf 8560226100085774745656) (lf 114910844559503)) (node (lf 103916265447589) (lf 116559910174766) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 9150503900445091135552) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298226494919463764140) (lf 1099009161364930670) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253979) (lf 3440973) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 136349911810076) (lf 1564861) (lf 1564861)) (node (lf 12691900407449987498068) (lf 882790748243132424) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1990771) (lf 7969930263337716285448) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543626759) (lf 8121147481) (lf 7674638250666331865110) (lf 1543626759)) (node (lf 1417261) (lf 7084252365015470014480) (lf 1417261) (lf 1417261)) (node (lf 5839052807) (lf 117659958689846) (lf 5839052807) (lf 5839052807)) (node (lf 1013431976714764496) (lf 1130504672546062372) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7527046286980775231620) (lf 8523751521) (lf 7305739412282139934768) (lf 7527046286980775231620)) (node (lf 62125695672337) (lf 112160655638556) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966988999) (lf 7527091332868290822190) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803301) (lf 1098986071620747332) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3227941) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 9298239982621621616704) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114734831) (lf 7305550239107557474312) (lf 17114734831) (lf 17114734831))) (node (node (lf 10551816850382935736334) (lf 3490145) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 9298023790048298139676) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 1107970729612066824) (lf 680011) (lf 680011)) (node (lf 112434676557187077582389300) (lf 6789041407241773760524) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 7305658333200028598407) (lf 136905775554777) (lf 9003074039953478221846) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 136349106503696) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352517) (lf 139651667968076) (lf 5973352517) (lf 5973352517)) (node (lf 7852597349) (lf 936839992360697894) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671497359) (lf 3195139) (lf 8560181059691454447664) (lf 10671497359)) (node (lf 132503030833297) (lf 131951999451166) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 8855256909476329340980) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1130538759688732742) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 3457327) (lf 7969930297422576746566) (lf 99516339626131)) (node (lf 100617327796375) (lf 116561923440716) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 9372062994310682837068) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584211049) (lf 8781388844198808289288) (lf 7584211049) (lf 7584211049))) (node (node (lf 15101075613) (lf 3260781) (lf 15101075613) (lf 15101075613)) (node (lf 16980091061) (lf 9150359766565317345310) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 139104664461525) (lf 9002803818478277361676) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 80273610948740) (lf 140204444672243) (lf 7969786151448175050766) (lf 80273610948740)) (node (lf 125356406571173) (lf 3187075) (lf 125356406571173) (lf 125356406571173)) (node (lf 12819292319) (lf 95669054717996) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1130534357884059662) (lf 14832803997) (lf 14832803997))) (node (node (lf 15944059559947) (lf 2089211) (lf 8560226089090658467876) (lf 15944059559947)) (node (lf 61026184060943) (lf 7084369458605781860368) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 7895990184446622285868) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605750796) (lf 3244303) (lf 7674728341350577111096) (lf 10035389090457605750796)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 9372062981116543303732) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057823917) (lf 1130533264412213352) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532435) (lf 3473729) (lf 8781713142954398154832) (lf 118208171532435)) (node (lf 106115288719541) (lf 138555109113976) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 1130481580922486792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192074417) (lf 7674728314962298044424) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10000375941) (lf 9372063017957968363734) (lf 8560172037099036901396) (lf 10000375941)) (node (lf 126456052433063) (lf 100065222246416) (lf 126456052433063) (lf 126456052433063)) (node (lf 5704818693) (lf 136351119769646) (lf 5704818693) (lf 5704818693)) (node (lf 17114587351) (lf 792718756635082774) (lf 17114587351) (lf 17114587351))) (node (node (lf 112709673787525) (lf 1148555360443678942) (lf 7969876236634862157862) (lf 112709673787525)) (node (lf 8781505959783715651726) (lf 9298239956233342550032) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 7822338316140471222316) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911047) (lf 891820488761327684) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456909) (lf 3391773) (lf 8707836081472738623544) (lf 11879456909)) (node (lf 134702591025301) (lf 138550143057966) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 9150539929242110165056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324271) (lf 1130538762775740532) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269907) (lf 3391829) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 9150359765465805717532) (lf 2056381) (lf 2056381)) (node (lf 136904298930389) (lf 936833943771676680) (lf 136904298930389) (lf 136904298930389)) (node (lf 16443662547) (lf 9076734907762302648328) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764917767) (lf 8121131113) (lf 7674674279463350894614) (lf 4764917767)) (node (lf 59926672416805) (lf 9150287701274697891856) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503777927) (lf 139650191573046) (lf 15503777927) (lf 15503777927)) (node (lf 942183) (lf 936838892849070116) (lf 942183) (lf 942183))) (node (node (lf 25839664226311) (lf 8389599329) (lf 8707691961886615994416) (lf 25839664226311)) (node (lf 11216124826914795126800) (lf 136349911810076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040681671) (lf 8855301942174068244526) (lf 16040681671) (lf 16040681671)) (node (lf 136355080093924) (lf 1130517868967493702) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161207443) (lf 3162407) (lf 8781587035567761784900) (lf 14161207443)) (node (lf 65424633258007) (lf 131953610063926) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510330671253) (lf 9372081002112122585152) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773485231) (lf 8707502788712033533960) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86441664369572064459407374) (lf 3228003) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 9150539909450900865052) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 698140415009931276) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 7231790286609372577804) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 79174032212100) (lf 136905775325369) (lf 7231916400593078714404) (lf 79174032212100)) (node (lf 97318390243469) (lf 6715389541134645952528) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973254153) (lf 131955757547606) (lf 5973254153) (lf 5973254153)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480967) (lf 3326211) (lf 8560226095687728234544) (lf 10671480967)) (node (lf 1080961229026328720) (lf 1409068) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 8855301945472603127860) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930637) (lf 1130531063778312272) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670533) (lf 3244337) (lf 9076734941847163109446) (lf 117108525670533)) (node (lf 135801968320663) (lf 138552156323916) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 9372026971011221946454) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584210993) (lf 8707610875103090622472) (lf 7584210993) (lf 7584210993))) (node (node (lf 123158188507292) (lf 3244399) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 698140415144149006) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618513108) (lf 7969885229540465754124) (lf 9298276040563618513108) (lf 9298276040563618513108)))))) (node (node (node (node (node (lf 155653) (lf 9298276040562678857908) (lf 9002947933666353479692) (lf 155653)) (node (lf 29140078338053) (lf 3178869) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309039) (lf 9150449838557864919070) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 882790748645785614) (lf 8389369941) (lf 8389369941))) (node (node (lf 9664798852) (lf 1121531563521933528) (lf 7674674287159932289060) (lf 9664798852)) (node (lf 130303739076749) (lf 9150359758868735950864) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047159817) (lf 138553498501216) (lf 7047159817) (lf 7047159817)) (node (lf 15906709733) (lf 1098969578946330662) (lf 15906709733) (lf 15906709733))) (node (node (lf 9346855575561) (lf 3178761) (lf 8560262124484747264048) (lf 9346855575561)) (node (lf 3691421747) (lf 1671244) (lf 3691421747) (lf 3691421747)) (node (lf 7583965201) (lf 8855355988668131672116) (lf 7583965201) (lf 7583965201)) (node (lf 110016382146554406048989228) (lf 1098992668690514000) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954862087519248530) (lf 3178809) (lf 9003056051943247773766) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 138552693194836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 9298276029010826690656) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584194641) (lf 7969786148149640167432) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 4630585349) (lf 140204444672183) (lf 7969930266636251168782) (lf 4630585349)) (node (lf 56628540203047) (lf 3359103) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 1130504671472320532) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217674757) (lf 8389500989) (lf 8707836070477622345764) (lf 42334217674757)) (node (lf 97318524510375) (lf 8855301925681393827856) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827885064449117683724) (lf 7896017206044386557996) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986864231) (lf 882806692436803640) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316511015053) (lf 3408145) (lf 9002893914660080746552) (lf 97316511015053)) (node (lf 64325255864357) (lf 136350985551916) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 9298239977124063477814) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590573) (lf 1130538761970434152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 819742003734659206) (lf 3293509) (lf 9076861052532334362712) (lf 819742003734659206)) (node (lf 1116998273120780468) (lf 7895918118056491204636) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 5973401685) (lf 738675560167014408) (lf 5973401685) (lf 5973401685)) (node (lf 132506789224625) (lf 9076680864566774104072) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 13221798021) (lf 9372058511608756486326) (lf 8707800032884510294036) (lf 13221798021)) (node (lf 3154485291) (lf 131951059927056) (lf 3154485291) (lf 3154485291)) (node (lf 125908377182341) (lf 123157382692916) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 1044920335768289302) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093893) (lf 8523849849) (lf 9002947947960004640806) (lf 112710479093893)) (node (lf 26941189365777) (lf 86871887822876) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 8855446056262632734764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 1130522266879852612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559497) (lf 3359007) (lf 9076861034940148318264) (lf 114910844559497)) (node (lf 9002839869819446395028) (lf 116560312827956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 9298122889031309770816) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13503584177088541540398) (lf 7674476113383164837896) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10478164998020038606868) (lf 3490135) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 7896017197248293535772) (lf 1466539) (lf 1466539)) (node (lf 136354476007636) (lf 1130531058946473992) (lf 136354476007636) (lf 136354476007636)) (node (lf 9224480056519836713138) (lf 9003056017858387312648) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 66528305946681) (lf 8707800033984021921814) (lf 13355786375)) (node (lf 90673421184014633310388236) (lf 94567664025616) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4765294601) (lf 138551351017536) (lf 4765294601) (lf 4765294601)) (node (lf 1990885) (lf 1071946881670430756) (lf 1990885) (lf 1990885))) (node (node (lf 9961448974183116652550) (lf 8121098337) (lf 7969876242132420296752) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 95668115193886) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040648847) (lf 9150666020136072118318) (lf 16040648847) (lf 16040648847)) (node (lf 7315742795) (lf 1062958374113345606) (lf 7315742795) (lf 7315742795))) (node (node (lf 46731190509587) (lf 3326247) (lf 8781623064364780814404) (lf 46731190509587)) (node (lf 135802102669491) (lf 116561118134336) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 9150548943038434689100) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114718383) (lf 8707529810309797806088) (lf 17114718383) (lf 17114718383))) (node (node (lf 12953313437) (lf 3211625) (lf 12953313437) (lf 12953313437)) (node (lf 8389107741) (lf 131951999451166) (lf 8389107741) (lf 8389107741)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027)) (node (lf 134706483601589) (lf 6789194529629104635916) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1161938600137375748) (lf 66528440148023) (lf 8707908114877520871436) (lf 1161938600137375748)) (node (lf 1315106069726666756) (lf 3162487) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8523341871) (lf 9298122870339612098590) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 1130517865209397262) (lf 8389369885) (lf 8389369885))) (node (node (lf 11476770955) (lf 1121531562716496056) (lf 7969876235535350530084) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 8855220860888101011472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 139654083887216) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 1130511270421233712) (lf 16443613413) (lf 16443613413))) (node (node (lf 44531361898505) (lf 3293449) (lf 8707908134668730171440) (lf 44531361898505)) (node (lf 12282405043) (lf 1966192) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 9298113875234985246772) (lf 14027432081) (lf 14027432081)) (node (lf 132507057873101) (lf 1130531064315183192) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 3359035) (lf 8560262142076933308496) (lf 1237015)) (node (lf 66524279136309) (lf 138552827412566) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164759) (lf 9372063014101892137072) (lf 135804116164759) (lf 135804116164759)) (node (lf 7584161841) (lf 7305739390291907379208) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 2483200005) (lf 140204310421719) (lf 7231871355800711905300) (lf 2483200005)) (node (lf 1324114369164140550) (lf 3178881) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953575601) (lf 139649520484396) (lf 12953575601) (lf 12953575601)) (node (lf 6376054815) (lf 972862741596012564) (lf 6376054815) (lf 6376054815))) (node (node (lf 81000834017446539126980612) (lf 1139548161054703804) (lf 9076861023945032040484) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 8855355968876922372112) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 9297969755648862617644) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798631) (lf 936849887965347896) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 3195157) (lf 8707755016679445807160) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 100067235512366) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 7822338327135587500096) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368016167084) (lf 1130537662727225452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419851398) (lf 3342663) (lf 9076870070726705397868) (lf 963870386419851398)) (node (lf 499755) (lf 98966515908636) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 1130500272620437512) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367919390896) (lf 8707754990291166740488) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1543577607) (lf 66528440393817) (lf 8707601875600417259542) (lf 1543577607)) (node (lf 11745452171) (lf 6346382602065745772560) (lf 11745452171) (lf 11745452171)) (node (lf 125358554259588) (lf 139650057355316) (lf 125358554259588) (lf 125358554259588)) (node (lf 15101305049) (lf 747687708499165220) (lf 15101305049) (lf 15101305049))) (node (node (lf 7526974222789667537028) (lf 8523817073) (lf 9003074048749571244070) (lf 7526974222789667537028)) (node (lf 62125695688721) (lf 98966515908636) (lf 62125695688721) (lf 62125695688721)) (node (lf 8707854109071898083468) (lf 9298276000423524368428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121032805) (lf 1130533261996294212) (lf 8121032805) (lf 8121032805))) (node (node (lf 1543675923) (lf 3490079) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 31339772796967) (lf 136351522422836) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 9298167925027583557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735783) (lf 6493893499862860808200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832345229) (lf 3375457) (lf 14832345229) (lf 14832345229)) (node (lf 2056363) (lf 7896071240443822080028) (lf 2056363) (lf 2056363)) (node (lf 1007709) (lf 1130534357481406472) (lf 1007709) (lf 1007709)) (node (lf 66528305913909) (lf 9076861008551869251592) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 11208417415) (lf 66527500640313) (lf 8781623039076013375510) (lf 11208417415)) (node (lf 97318390292645) (lf 112159850332176) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159879) (lf 131955086458956) (lf 7047159879) (lf 7047159879)) (node (lf 133056612319460) (lf 1130511269750145062) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 96216999387271) (lf 14167666970339222224960) (lf 9002893910262034235440) (lf 96216999387271)) (node (lf 132503030849681) (lf 112160789856286) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071978771065159822) (lf 9372080992216517935150) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943819) (lf 1098987171132375110) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981046450943836164) (lf 3506477) (lf 9003074065242245660740) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 136352327729216) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 9298239989218691383372) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211053) (lf 7674584199774221926408) (lf 7584211053) (lf 7584211053))) (node (node (lf 15101075615) (lf 3178861) (lf 15101075615) (lf 15101075615)) (node (lf 16980123837) (lf 6641602572536254922782) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 972862741059141644) (lf 1728715) (lf 1728715)) (node (lf 136905641205973) (lf 8560081960708442816524) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1138823) (lf 113039213253971786519461942) (lf 7674584203072756809742) (lf 1138823)) (node (lf 125905692565637) (lf 3342711) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 9298275992726942973982) (lf 12953575583) (lf 12953575583)) (node (lf 15101304989) (lf 1062934733740933134) (lf 15101304989) (lf 15101304989))) (node (node (lf 13624500363) (lf 1007731) (lf 7969885242734605287460) (lf 13624500363)) (node (lf 26941189349415) (lf 9150395787665754980368) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 6641611587432091074604) (lf 1679437) (lf 1679437)) (node (lf 16443547813) (lf 1130517867491098672) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398541) (lf 3244301) (lf 9003074054247129382960) (lf 44533509398541)) (node (lf 16308953267) (lf 95669054717996) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 9298239976024551850036) (lf 132506252353741) (lf 132506252353741)) (node (lf 130307900154029) (lf 1098997064119549979) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256777044239291965458) (lf 3350935) (lf 8781695128555888640080) (lf 10256777044239291965458)) (node (lf 1405189058262908980) (lf 136355548954736) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9076798002144061571270) (lf 698134917183275016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107217) (lf 8707691939896383438856) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10000343173) (lf 140204310323383) (lf 8560117993903508357140) (lf 10000343173)) (node (lf 127005338427527) (lf 94567664025616) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 116559910174766) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 1130537656821645332) (lf 17114603743) (lf 17114603743))) (node (node (lf 95118293049483) (lf 2089087) (lf 7674674288259443916838) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 9150593946049359642640) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 9150449846254446313516) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257863) (lf 1130531062167699512) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940489) (lf 3293463) (lf 8707800052675719594040) (lf 9731940489)) (node (lf 134702859493557) (lf 117659421818926) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972254741) (lf 9298077853035035983936) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007367613317292) (lf 1130537662861443182) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 221203) (lf 3457357) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 139648446742556) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 1130511267736879112) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913395) (lf 8560226073697495678984) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617368583) (lf 8121147449) (lf 7969786155846221561878) (lf 2617368583)) (node (lf 26941055131685) (lf 7526974222785304559632) (lf 26941055131685) (lf 26941055131685)) (node (lf 1468229559387742214) (lf 131953610063926) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 876645) (lf 882795697320525860) (lf 876645) (lf 876645))) (node (node (lf 7527046286980976582788) (lf 8523751489) (lf 7674674293757002055728) (lf 7527046286980976582788)) (node (lf 62126769446929) (lf 116558702215196) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040730823) (lf 8855256906177794457646) (lf 16040730823) (lf 16040730823)) (node (lf 1117024664621465828) (lf 1130537660042870852) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013707411) (lf 3260709) (lf 7969930296323065118788) (lf 12013707411)) (node (lf 65424767508519) (lf 112162400469046) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 9372026958916594040896) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735727) (lf 7674485120582419595272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10551960965571011592206) (lf 3514795) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 9371810766343270563868) (lf 4362575917) (lf 4362575917)) (node (lf 1007699) (lf 1130538755527983112) (lf 1007699) (lf 1007699)) (node (lf 112434676557187077582258228) (lf 7674485122781442850828) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 1122313) (lf 136905775554745) (lf 9076861016248450646038) (lf 1122313)) (node (lf 130303739125925) (lf 138548129792016) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047094341) (lf 131955623329876) (lf 7047094341) (lf 7047094341)) (node (lf 7047258181) (lf 1130517866820010022) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745239183) (lf 3219847) (lf 8707755012281399296048) (lf 11745239183)) (node (lf 132504104607889) (lf 136350046027806) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510223437) (lf 9297978767246163886132) (lf 6510223437) (lf 6510223437)) (node (lf 68726792478797) (lf 972891879123910736) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670547) (lf 3506479) (lf 8560226107782356140102) (lf 117108525670547)) (node (lf 135801968418967) (lf 117661435084876) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 9372081008709192351820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 7231871349203642138632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15101075601) (lf 3309933) (lf 15101075601) (lf 15101075601)) (node (lf 12684992669) (lf 7527055295275178770462) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 139104664461493) (lf 7674674273965792755724) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 1089541) (lf 136905775538391) (lf 7674674275065304383502) (lf 1089541)) (node (lf 125355869642884) (lf 3219847) (lf 125355869642884) (lf 125355869642884)) (node (lf 17114325175) (lf 98967589650476) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 738675560972320788) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957888523) (lf 2056435) (lf 8707800041680603316260) (lf 24740957888523)) (node (lf 61026049777679) (lf 9150404794865009737744) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 8855220876281263800364) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 1062946279485440048) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750792) (lf 3260687) (lf 7969876246530466807864) (lf 10035389090457605750792)) (node (lf 31339638579237) (lf 112161729380396) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653840) (lf 9372080995515052818484) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 139104396091597) (lf 1071984265065775208) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782145171) (lf 3506497) (lf 9003074071839315427408) (lf 118209782145171)) (node (lf 136901614297269) (lf 139654620758136) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061472918) (lf 698139315229851656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507191877809) (lf 7969876220142187741192) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074117765) (lf 9372063017957968363702) (lf 8781532965983954173972) (lf 11074117765)) (node (lf 126455515504774) (lf 105562780467216) (lf 126455515504774) (lf 126455515504774)) (node (lf 11953940565911115702276) (lf 139649654702126) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 14967038111) (lf 792716006044074006) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293082253) (lf 1148555360443678910) (lf 8707745999584586399782) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 9372026932528314974224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 8265060173910305767468) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911015) (lf 1130512371275055172) (lf 16040911015) (lf 16040911015))) (node (node (lf 14026940557) (lf 3440925) (lf 8781623057767711047736) (lf 14026940557)) (node (lf 134702322458773) (lf 139649654702126) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 9298113881832055013440) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826438291503) (lf 5239505895649074839560) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 3424597) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 7895990175650529263644) (lf 1564851) (lf 1564851)) (node (lf 123159866687700) (lf 1130517864806744072) (lf 123159866687700) (lf 123159866687700)) (node (lf 16443662515) (lf 8560262102494514708488) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4765048839) (lf 8121131097) (lf 8707691947592964833302) (lf 4765048839)) (node (lf 59926672416781) (lf 9297861653864642740240) (lf 59926672416781) (lf 59926672416781)) (node (lf 126458200121478) (lf 112163071557696) (lf 126458200121478) (lf 126458200121478)) (node (lf 942187) (lf 1130517866685792292) (lf 942187) (lf 942187))) (node (node (lf 25840603766799) (lf 8389599297) (lf 8781478938181588418608) (lf 25840603766799)) (node (lf 91882494649641645491191824) (lf 138548935098396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 13624729743) (lf 9150449847353957941294) (lf 13624729743) (lf 13624729743)) (node (lf 136355549880550) (lf 972886381565771846) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161436819) (lf 3211559) (lf 9002947964452679057476) (lf 14161436819)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470204565) (lf 7896161338824648720460) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040943791) (lf 7231790284410349322248) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671546511) (lf 3260771) (lf 10671546511) (lf 10671546511)) (node (lf 4094074909) (lf 9298239962830412316700) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643)) (node (lf 136905641320661) (lf 7674512144379207122956) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 79174032212100) (lf 136905641238745) (lf 7305703376888051138596) (lf 79174032212100)) (node (lf 130304007577765) (lf 7084324422609508073488) (lf 130304007577765) (lf 130304007577765)) (node (lf 7046995977) (lf 136353804124246) (lf 7046995977) (lf 7046995977)) (node (lf 7315693605) (lf 1062940781927301158) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222791) (lf 3350935) (lf 8707800048277673082928) (lf 11745222791)) (node (lf 8855301943827497320592) (lf 1425454) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395921) (lf 9150449850652492824628) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722466349) (lf 1062963871671484496) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 3309873) (lf 8560262136579375169606) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 139651667968076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 9372062999808240975958) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856716849) (lf 6789194527430081380360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1008911880251736208) (lf 3260783) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4362592311) (lf 8855247890182446678046) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 738675560569667598) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513076) (lf 8707754992490189996044) (lf 9298276040563618513076) (lf 9298276040563618513076)))))) (node (node (node (node (node (lf 90119) (lf 2023543) (lf 9076734909961325903884) (lf 90119)) (node (lf 55528894341157) (lf 3195253) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309023) (lf 9298023791147809767454) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1130511268139532302) (lf 6241820701) (lf 6241820701))) (node (node (lf 1138699) (lf 1121531563521933496) (lf 9002839860469435924516) (lf 1138699)) (node (lf 6936768500368374268044) (lf 9371720687753653223440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 828759098861748272) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854093) (lf 3211529) (lf 8707836077074692112432) (lf 26939175854093)) (node (lf 3557187603) (lf 1736788) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192721) (lf 9150503893848021368884) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824868412175078228012) (lf 1130537660848177232) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 954862087049461892) (lf 3211577) (lf 9076843028238220197958) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 139652204838996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 9372063005305799114848) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584194609) (lf 8560081958509419560968) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1409392645) (lf 136905775440087) (lf 8781713106670514438158) (lf 1409392645)) (node (lf 1324087980348203014) (lf 3383707) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 4362543153) (lf 131952938975276) (lf 4362543153) (lf 4362543153)) (node (lf 8523620447) (lf 882790749048438804) (lf 8523620447) (lf 8523620447))) (node (node (lf 42334217805837) (lf 114852565098911132447113276) (lf 8781623046772594769956) (lf 42334217805837)) (node (lf 105015240155303) (lf 9150449830861283524624) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 8264952087519248678956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927751) (lf 1130511270958104632) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697059469) (lf 3457297) (lf 7674737348549831868472) (lf 114908697059469)) (node (lf 64325255864341) (lf 138550008840236) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 9372026953419035902006) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 1071986464089030764) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963857191810515078) (lf 3342661) (lf 9003083083436616695896) (lf 963857191810515078)) (node (lf 136351858475188) (lf 8855148809891132719132) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882133) (lf 747682759421771784) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367919587536) (lf 7674737322161552801800) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 7231862348606289805445) (lf 2039929) (lf 9076861015148939018260) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 136349106503696) (lf 11745468587) (lf 11745468587)) (node (lf 125358554316997) (lf 131953475846196) (lf 125358554316997) (lf 125358554316997)) (node (lf 6510288977) (lf 1130531059885998102) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835717) (lf 8523849841) (lf 8707836071577133973542) (lf 112711552835717)) (node (lf 62125695688749) (lf 1277980) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 9150666019036560490540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 1044942876092203076) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3408159) (lf 9003083065844430651448) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 9371909865326282195008) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735787) (lf 7969624018563054534664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10478164998020038606860) (lf 3342681) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 8855247889082935050268) (lf 1466523) (lf 1466523)) (node (lf 778333) (lf 1062934733338279944) (lf 778333) (lf 778333)) (node (lf 2007157) (lf 9076842994153359736840) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 8121032793) (lf 9002947939163911618582) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 95667175669776) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352519) (lf 139650862661696) (lf 5973352519) (lf 5973352519)) (node (lf 1925351) (lf 1130537657895387172) (lf 1925351) (lf 1925351))) (node (node (lf 9961448981879765196806) (lf 8121098305) (lf 8560172052492199690288) (lf 9961448981879765196806)) (node (lf 132503030849709) (lf 98966650126366) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159878) (lf 9298239972726016966702) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040960235) (lf 1130533262130511942) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465157) (lf 3375405) (lf 9002983993249698086980) (lf 29139004465157)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 9298122895628379537484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372026984762366017710) (lf 8707538817509052563464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15100797085) (lf 3228009) (lf 15100797085) (lf 15100797085)) (node (lf 12953559221) (lf 136350046027806) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 1130511268005314572) (lf 1827019) (lf 1827019)) (node (lf 139104933028069) (lf 7231916387398939181068) (lf 139104933028069) (lf 139104933028069))))) (node (node (node (node (lf 1106053) (lf 69826975031351) (lf 8781713105571002810380) (lf 1106053)) (node (lf 1315106070263537668) (lf 3211639) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8523341855) (lf 9150666011339979096094) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 972862741193359374) (lf 15101305045) (lf 15101305045))) (node (node (lf 13624254603) (lf 1121530463204868280) (lf 8707745998485074772004) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 7084360451406527102992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 138555109113976) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 891809493645049904) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398543) (lf 3326217) (lf 8781695110963702595632) (lf 44533509398543)) (node (lf 12148170899) (lf 2031736) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 9371900851529957670964) (lf 16175079633) (lf 16175079633)) (node (lf 132507057873069) (lf 1062968269717995608) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650327059) (lf 3391803) (lf 8707836094666878156880) (lf 30238650327059)) (node (lf 66524816023607) (lf 139652339056726) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804653068487) (lf 9372081028500401651824) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129454063665) (lf 7674674271766769500168) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630683653) (lf 140204310421687) (lf 8781442893991406600212) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 85771570872336) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953559217) (lf 98967723868206) (lf 12953559217) (lf 12953559217)) (node (lf 8523603999) (lf 1044920335634071572) (lf 8523603999) (lf 8523603999))) (node (node (lf 81000834017453136398098436) (lf 1139548161054572732) (lf 7674638259462424887334) (lf 81000834017453136398098436)) (node (lf 96218744414351) (lf 9150539902853831098384) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 9371756731943835041836) (lf 130305886871749) (lf 130305886871749)) (node (lf 6912794663) (lf 1130517868027969592) (lf 6912794663) (lf 6912794663))) (node (node (lf 11879456911) (lf 3277077) (lf 9002902921859335503928) (lf 11879456911)) (node (lf 101716973740197) (lf 105564793733166) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771796639890) (lf 7896125303430559924288) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8855504637150434525356) (lf 1108015261108060268) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269787) (lf 3162443) (lf 9076897092324469669996) (lf 1269787)) (node (lf 417835) (lf 116558702215196) (lf 417835) (lf 417835)) (node (lf 66526963769429) (lf 828747552714588168) (lf 66526963769429) (lf 66526963769429)) (node (lf 1085498367650955440) (lf 9002902895471056437256) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 2617319431) (lf 66528440393785) (lf 6789194535126662774806) (lf 2617319431)) (node (lf 15772016811) (lf 6420169578360718196752) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276964839556) (lf 105565330604086) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15101305041) (lf 792723704772952100) (lf 15101305041) (lf 15101305041))) (node (node (lf 7527046280383705464964) (lf 8523817057) (lf 9076861025044543668262) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 100066027552796) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027415751) (lf 7527082325669036064814) (lf 14027415751) (lf 14027415751)) (node (lf 13282196226605860044900) (lf 1071964473856475204) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5570224147) (lf 3178789) (lf 8707755023276515573828) (lf 5570224147)) (node (lf 31339772796951) (lf 138550545711156) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510599237829) (lf 9371954901322555981888) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194343) (lf 6789041405042750504968) (lf 16175194343) (lf 16175194343))) (node (node (lf 8117414155484147122316) (lf 3408225) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 8855301932278463594524) (lf 2056347) (lf 2056347)) (node (lf 778323) (lf 1098963530357309448) (lf 778323) (lf 778323)) (node (lf 68727329169461) (lf 9003083039456151584776) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13355901063) (lf 113643491687329514818043960) (lf 9076770944255903072278) (lf 13355901063)) (node (lf 97318390292621) (lf 116557896908816) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973270537) (lf 136353133035596) (lf 5973270537) (lf 5973270537)) (node (lf 1876069) (lf 891803996086911014) (lf 1876069) (lf 1876069))) (node (node (lf 9731956871) (lf 3162371) (lf 7674737344151785357360) (lf 9731956871)) (node (lf 106114751766673) (lf 116558836432926) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065127054) (lf 7084369478396991160372) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943787) (lf 1130537660177088582) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645083369476) (lf 3359023) (lf 9076861041537218084932) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 138551351017536) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 9372026965513663807564) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946257) (lf 7969732104954111623176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12953297041) (lf 3195245) (lf 12953297041) (lf 12953297041)) (node (lf 12685058221) (lf 7527046288075924013086) (lf 12685058221) (lf 12685058221)) (node (lf 2056403) (lf 1044920335097200652) (lf 2056403) (lf 2056403)) (node (lf 136905641205941) (lf 8707655913298387664908) (lf 136905641205941) (lf 136905641205941))))) (node (node (node (node (lf 1204359) (lf 113038991888536552793096246) (lf 7674593210272011567118) (lf 1204359)) (node (lf 125906229436549) (lf 3424633) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 9372062969021915398174) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 1130533258372415502) (lf 14832804045) (lf 14832804045))) (node (node (lf 7453250302387237781643) (lf 1007723) (lf 8707755005684329529380) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 9297969740255699828752) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 7084333445201925619756) (lf 44535388921925) (lf 44535388921925)) (node (lf 15369543845) (lf 972874286937866288) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398537) (lf 3162383) (lf 9076861030542101807152) (lf 44533509398537)) (node (lf 16308920467) (lf 98967589650476) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 9372026952319524274228) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104396091621) (lf 1130538760896692312) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10256777044238822162438) (lf 3375425) (lf 9003056057440805912656) (lf 10256777044238822162438)) (node (lf 1405189058732695606) (lf 138554572243056) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8191327264458147414166) (lf 1130480481410842632) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107185) (lf 8781478916191355863048) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11074084997) (lf 140204310192311) (lf 7305793440084505690132) (lf 11074084997)) (node (lf 127005875298439) (lf 95667175669776) (lf 127005875298439) (lf 127005875298439)) (node (lf 5704884293) (lf 117659421818926) (lf 5704884293) (lf 5704884293)) (node (lf 15101321375) (lf 747682760361295894) (lf 15101321375) (lf 15101321375))) (node (node (lf 112710479093899) (lf 8523800687) (lf 7305793449980110340134) (lf 112710479093899)) (node (lf 8781505959783715651750) (lf 9371954874934276915216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 9298023798844391161900) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257831) (lf 1062950677531951160) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316510998665) (lf 3326231) (lf 8781587028970692018232) (lf 97316510998665)) (node (lf 101716973625493) (lf 131953073193006) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 9371864829330008408128) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 1108016360619688046) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 3490125) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 6641602571436743295004) (lf 1548459) (lf 1548459)) (node (lf 136903762043093) (lf 891797947497889800) (lf 136903762043093) (lf 136903762043093)) (node (lf 7852679219) (lf 8707800026287440527368) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764852231) (lf 66528440295513) (lf 8707655918795945803798) (lf 4764852231)) (node (lf 59926403964965) (lf 7822122127965194256400) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 136351656640566) (lf 15503909063) (lf 15503909063)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 8523620417) (lf 7969822198936891752496) (lf 1171471)) (node (lf 11215908654132681342992) (lf 117658213859356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027382927) (lf 9150404811357684154414) (lf 14027382927) (lf 14027382927)) (node (lf 1117024664621465828) (lf 1130538759554515012) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161191059) (lf 3309861) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 65424767508503) (lf 116560447045686) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 9298276011418640646208) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194287) (lf 7969633025762309292040) (lf 16175194287) (lf 16175194287))) (node (node (lf 10551960982613777399830) (lf 3162467) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 4362575901) (lf 4362575901)) (node (lf 614427) (lf 698136016963354636) (lf 614427) (lf 614427)) (node (lf 112434528969722038816768052) (lf 7969633027961332547596) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1140924423) (lf 136905775456473) (lf 7674593222366639472676) (lf 1140924423)) (node (lf 130303739125901) (lf 6420241635954756255760) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436383241) (lf 136353669906516) (lf 5436383241) (lf 5436383241)) (node (lf 7047258149) (lf 972868789379727398) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671480971) (lf 3260675) (lf 9002902917461288992816) (lf 10671480971)) (node (lf 864788446912544912) (lf 138549069316126) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7583965261) (lf 7527136372163099492404) (lf 7583965261) (lf 7583965261)) (node (lf 68726792478765) (lf 1130522267685158992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117110136283283) (lf 3178801) (lf 8707800060372300988486) (lf 117110136283283)) (node (lf 105015642742935) (lf 131955086458956) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 9372081013107238862932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856913457) (lf 7305658325498614562824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 105563720745104) (lf 3162479) (lf 105563720745104) (lf 105563720745104)) (node (lf 16980091053) (lf 9371729702649489375262) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 1098963530625744908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664330421) (lf 7674728317161321299980) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 872488965) (lf 136905775538359) (lf 7305793436785970806798) (lf 872488965)) (node (lf 125356406513796) (lf 3391869) (lf 125356406513796) (lf 125356406513796)) (node (lf 12819226783) (lf 105564659515436) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 1130493676355878932) (lf 14832738461) (lf 14832738461))) (node (node (lf 24740957921293) (lf 2056427) (lf 8781587017975575740452) (lf 24740957921293)) (node (lf 91276186993368266130636814) (lf 9371765723749927010320) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 7084360466799689891884) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986815079) (lf 1071953478740197424) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389090457605734408) (lf 3293455) (lf 8560172056890246201400) (lf 10035389090457605734408)) (node (lf 31339638579221) (lf 116559775957036) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 8855301946572114755638) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 1130534363923857512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532423) (lf 3547567) (lf 9076861048134287851600) (lf 118208171532423)) (node (lf 136902151184567) (lf 139654889193596) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798001593970114710) (lf 1130484879457419272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507057856721) (lf 8560172030501967134728) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221601413) (lf 9372063017957968232630) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 126456052375686) (lf 112159850332176) (lf 126456052375686) (lf 126456052375686)) (node (lf 125908377247941) (lf 105565196386356) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 882790749182656534) (lf 2089183) (lf 2089183))) (node (node (lf 112710479126669) (lf 1148555360443547838) (lf 8781532975879558823974) (lf 112710479126669)) (node (lf 8781505959233624260750) (lf 9298275985030361579536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 8855355984270085161004) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781959) (lf 936856485035114564) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559501) (lf 3473693) (lf 9002983986652628320312) (lf 114910844559501)) (node (lf 6936804533563976614036) (lf 100067638165556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 9371900858127027437632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503584177088541573222) (lf 6493884492663606050824) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1286173) (lf 3539285) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 8855220867485170778140) (lf 1564843) (lf 1564843)) (node (lf 1117015867454570708) (lf 972862740790706184) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577880275) (lf 8707836055084459556872) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9597689991) (lf 8121131065) (lf 7674728322658879438870) (lf 9597689991)) (node (lf 59926403915789) (lf 9371648630159615164432) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399685) (lf 116561118134336) (lf 5436399685) (lf 5436399685)) (node (lf 1594336947366314084) (lf 972867689868099620) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 25840603750411) (lf 8389533793) (lf 9002839867066505691184) (lf 25840603750411)) (node (lf 11216124835161333678096) (lf 139648446742556) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040681615) (lf 9298023799943902789678) (lf 16040681615) (lf 16040681615)) (node (lf 136355549880548) (lf 1130522267014070342) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 7748434236364146507923) (lf 3227943) (lf 9076734940747651481668) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 138550679928886) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406084) (lf 9150539935839179931724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718439) (lf 7305577260705321746440) (lf 17114718439) (lf 17114718439))) (node (node (lf 12819095695) (lf 3309923) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 94568603549726) (lf 8389107765) (lf 8389107765)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635)) (node (lf 136905641320629) (lf 8559955859918876213260) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 79174032212100) (lf 136905641238713) (lf 7674638258362913259556) (lf 79174032212100)) (node (lf 103915728511117) (lf 7527046280379342618640) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159889) (lf 138552827412566) (lf 7047159889) (lf 7047159889)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745353871) (lf 3449251) (lf 8781587024572645507120) (lf 11745353871)) (node (lf 1080969475564880016) (lf 1474612) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62127843418129) (lf 9298023803242437673012) (lf 62127843418129) (lf 62127843418129)) (node (lf 59930162339885) (lf 1130533262801600592) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 117110136283269) (lf 3391797) (lf 8707836089169320017990) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 117661971955796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 9150666047623862812768) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584194665) (lf 7231916385199915925512) (lf 7584194665) (lf 7584194665))) (node (node (lf 123158188507280) (lf 3285391) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362592303) (lf 9150395795362336374814) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 747682759824424974) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618382004) (lf 7969930265536739541004) (lf 9298276040563618382004) (lf 9298276040563618382004)))))))
set_option maxRecDepth 524288 in
private def p39008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3db2998c14d03254c969928471090a424c84c807100de01ac83b904b202a04147f1932d21424cac815932f10b642143519099213a2c3c43d90a326221dfe3bf930fa61e2592997c35310c60c9c94392eca65b003c349855308994cae0e59329801e005c2aa8182a64b4c94845847d1ed909fe42d90a084df09fc13783d0a64f1ae442d92eb21414c96845806508c6424a991c14d20554c8642890a2a63f19ac3b345818b0215f42fb531d853208aa2cec32702dd166e2cd85e50b394c6e3bf86cea633148c2cc53178f721a4c33653158d26154c94b531383964af2988c35f25d94c3672e8e5b261a4a5c22684471eda007401f848b009a3f8c2fb8111097a01e484e890f0f0619c4987c99513d61b3a986c66f0d261a3c850909d0f061b3c3da89e5143a281c45187d2a617008c00f8fe2a613272c486530780c202021c2c6bf00ca11721c1c383077a0e12982c68710fa1b6a981c0330242210a980c68710fe1b6a97fc0530112003297ec7fb06221cd297dc03700ca020297cc1ab0352004c079807ca5ef257c97aca1112354bce3349214a5e3004c00781a4a5df003c0d352ed8d46016411652eb8f7221d442052e9829a0d4c1168349832e25844ff8932868b0d241da8344a3db01c48f652e78cbe20444ec8a1d141d4b9631f8753117547e621091f8a5c71a2436a4c87990e4b8647192df91ae324a643cc851196321a96ec5e10bb6107445f41ad806601ec00a80ce835306b400b81a8a5b7209492a52d9807a0862402c48b09d11ffe0a981808e6b201433287fe8e631cd43318730a5af0eec1d988c092d7280c4b552d58f961f3469e409389de139c0498100a5a7091415142218d2e0882968c54d0bed4b3e04580ca86cb0dac1b283d0a59b054c0d352cb8cc2198c3b352c98d1e477a963c02904be0832962c153030d4b0e0be8342a1ff022c08048438116033a41fc83f0cd2210a87ed0fd21fe1dac87d52c18d820902255c4130955260e50c8982a57f20344048b6084930a24148824901994af604580cca57706f40db80cca57314943e252b7943a281a95ac24900354ace14b80e4a5630d5411652af92aa4ab64ff8a08a5570c341e852a987720f2c14352a78086060a952c6bd0cd94a8e4eb8904a543056c2be852ea53f18cc274495192a22874483497b942225ea94eca1b12ed4a6e24184691b714a6612382b49c6b3ae41918e34937b28644de52978072113294ac66d113a1efc2fb52938086113250bc6b10dad23fe47f8a16a523178c2fa84c4a51f290c51d819114614a2e44e928aa51b24544a9528b8f7617da944c3230cee00b41075287872a256c50d8984a50b091c0488100a5071fdc457528182a6060a06ac64308462302068c0d10022035293fc4fd023549f644d863b106e22fa93dc89b103622fa93cc7f30fc219b2458c89b082e18d445f86b907da184c45892778dce49a293ac63524e112ae12382e30575129625285cb095549ce44c86190fd222ca938c89b082e2302937c5771387270c4a44b9397222e4c4708b68a4db1874458526b8922227c31f875911820efc3785269913222bc45887b90d1a19b20c5c2eb0f5106160c280130315499e34a8339043d0216042800f010549960308082a4c7010c22448f5801a23d447952619136206c45f85e50f89497e21088c2a4bb1a24223525b8d161b6292cc6770419495e1b6823ea4ab10748f052538d8608f2928c7a50db9493e2c1845ca49b1af411e524b8d6e08f2924c091055e04021f5c3eb03f1491e0ff861503ed49162a785f6a4870c541e852418c2e132291fc6b508b948f6186837ea46b077491a8100a477010c0c35239a432261a91bc327214148d600c81a6a46722dc589523191a62c32917c1530355230e44d88c2a45b27fc4c4522b916e34aa914c0450035489e34784bd088d489630b85f6a447287449649f7943627da910c4cf09a6162c2fb4e1b9c3638642fb521f8d2e0114225521d9396269290dc1dd034a00640805219943a254290bc38b15fd48562c2845c92b3160c42048fd91fa256204bc1bd012d0a9615382a507a1484e1938d0aa4231aec36182b6a41718442458509098947f626b920a928b47f44a2520f91a62dda906c89b1181482e26a82baa4131b0411f520782b20692902c1530349480e57581e715a1480646f8cdea3ff03fc15d51fd944e27320bac17b02ea006a8fdc1ed03e62b128fcc89b0c7e1d9446051f78d86090248aca11122924be4ff892e93e328444f851f58c2213128f9c61323e30fcc8f7c899116147b6361823e9383289c4e051eb9252273a8f4c9cf12d328844b449c593aa27124e1c8ff1385479e4d289cb12ad47961f491daa3c7260450c893ca3c3226c45e51df8dce1cb236fc247056d1b7636e86610dbd477635c883ca3b7091c14649019202249c08d493b933224a6510893a9207240c494497f944225fa8ecc7b90ffd475e2d3851f0a7d475628f8576a3a70cbc8e751d1861a473e12383ef07a147360d8860d0389472e29785f6a3931a4c22651c7929e275e50d895a91e323c44eb865e92e7280c4b9496f944e25ba8e2c1530035470e2918562943f288450f51c1932e46fe5138944929b27544a64a25944e28928dec3ef051146ee4818940a37306c404f81c7236f046c8dac93b144224928d9c6f1079617da8d8c49109cd) (ReplayFast.packedGroup 6 0x1a24845866f271600bc21e4a0b894205b22e1d09b06f21a1484e868921160abc16f8f6d013a41dc842907f0b86054c01a93cb271a006c081812112ba021c7f18a1d0056097425089130159170e84d83790d0e4284344866f013a0abc83b908500ba40ac9c583270b86428c95887b5109e25943eb89951415170e2c385c10b86183c2b3852727fb07740d34379855e0b7c7b6907720fe1abc02e8379202a0a5c115895f1422246c99c80e5011205b21bcc2af05be3db41bc812927954e3602e938c86f30abc16f8f6d013a41dc842805d213639742ce837921464ac44b28995135a04a403e801303ba4fde357805d246b069c460c56b08a90de635985870daa17042e1860f06f21ee43df856686f3210441d83790c6a230409487552469167601c812900f9027615782df1eda41dc842907f0d5e017484d904b06a64f5c4ae8a1d125a02742ce902b2796040c9ea459d8d0e4284344908b271600bc2ce409d855e41dc02e908520964f5c4b28995135a1abc04e93dda14615cc22a409d855e41dc02e908520fe412c9eb895b143625dc16f8f6d21361acc36a809d202a0a5c9afd35f2673041c0b6d3b91fc5027615782df1eda04a404e908b007201f204ed04b210a0abc16f8f6d213641dc83f805d27ae256c50d89770d661b5409493cb205625844ff893306a605340c981d10d5e4ba42b5876912ba287449688f3267200bc0088033001a3f8c2e08531020205b4149809d01360b6a99cd09b0d660abc83b805d210a412c9eb895d143a24b447986af20564ba4017814d0ad60034043933927b64f7299cd04b029a4214298816f064e42843dc8841107610741be831300350b7e83b908520fe017484d846521161b7434487690db61ac4359909f21460a64958895b143625dc9fb844d084e00fc16f81111fc50abe84d86b726724264157805100ae3db480a93fb847a4fb607a8084a673426c23093b721150abe84d86b7055e492c36d86dd05da1a24845846501063db2157d08521360abc99c90a327f61a2434386852116428484e8465109e3db49838035006640ac1a28fe327160c9c2508d0b27da341a157d04b055e426c35b908527fa3db49db86db260a422c34290a1213a020401a803320560d147f1938b064e12845a293ed16854ff680a907f2136421423293410216422c03c8689120e2874479892d27d21134949803f20563f8c0a692fea7f7426c35b86daa7f31554949498d944e26341d853f7a10a15542a9902b27eb0d1485093f3864e213c5a653eba7d6262299cd33921354fc6371881726ea283a9f7c93327d727fc48542afa0fe426c35b908527d64edc36d823d260a422c34282af214242740408035006640ac1a28fe305164e2c19384a104ba328465193ed8c2e13329f5d09b0d6e3db49adc46526b54fa629885550aa640ac850859d829a16721b5c583108220ec31f836b11814f9e1a2832715fd4f9635a92e2a5474a8c113537da6fa4a5c84553e38f7220ea9c5c6890d0e4e2c84553e1932a24da9efc6850dce1e4c39753dda1420c9c29c816ea7b71a1c3dc88010ff6210418683f3067d4f661a283270a7231029ebc3532695484e84c908b205614d484290a1068a159490953d5826a04a47f1901501120a5c02a93d3845e4f4697b80e4a79f4ac43da881726ee25929e6c82b07054f2e01a807a8ad32d142b2c5650bba15a29e4c82b0b354d869b092f0a71b4d2c958834b271a428a9e3c5ed0bce16529e2c14101054f0e0949014a7830f1415a53bf84560b7c94ed29d12b54ef634386daa7770edc15a53b9806604d403e53b78d6e4d629daca1b12614ece35a866f0db54e1635a866f27094ec61a9822ca75f17b42ca537d8aaa155c9be908aa75b0cec2ab8800a757122c27653a9908e21dc43e90a3214222dc3da8812a7374e6c985535586aa0d4c9aa90a2a74f0a6461e53a58dc61c129d1c34b07514e86815939f829a065a9cec6b524294e6e35a8e5d1cb600740128021211640ac344844b089a12fc258845d0a9a4e3a9ccc7210f594e5e154924aa72b1a149c9c03f0982112a9c8c4bf096217da9c7c6390bed4e362c381aaa71714e485053898c96170a927c6b3249d4e1e3538740a62700ec081810b262640529c2d34d0dae422c3d0867b21394e0e0488250a703154c400925d0ff60fcc936537fa69a422a9bec67f21414dee40d866ca6bb1adc22e856b26ba205a3dec7bd07a14de62138396a6ef265450a5375943a276432f4ceba14642643cd9255213e214c45b8ac105da33ac14e812f20294d3635a9358a58b010c96240038006039219ac7b5214239742a9934d0ff6497419a926ca6e7281c3e953538a624d4a9b8c299052e4dbe84f84e520294db602792b18d5a4ac29b5c6e70e5d4da634286d6a6cf0dbc11f5365884e0e629b1c6850db54d860f483a8a6bf1da49a1535d869608fa9add08b26b31a2436d535789ca405414b907f0f361b729aac59320954d4e299853721164a4c81553519252251a40cc24f07a1205640c865b10294d3e1a591eca69b1ecc3da90a110fa1a1c400534b8d5e08b29a4c6b724ad4d1e4e78648a6731adc99c53458f0e4d0e21382dea683007401280212056422c2aa933f8d12113299ec1dd20294cee14b822aa6730dec11f5337839600ec94053358556492a999c2ab04794c960819325010a)) (q (ReplayFast.packedGroup 6 0x4264845888310ee21f43448a0b089a421485190a120560d142db832709d62d1c83b857300da412a073c0830092424c84d82af1eda0184031805f209641dc80a86af01ce1ac4359909f21460a742b9835f08a5039e84d82af1eda0cd436e808501ce41fc27782f52745039e1578f6d066a426c84993592116021408186db0d0a427498090a10cca19bc36e87690106017c80a806320ee018482580491cba0a5c073909f11460b7c1a583a707520f9c456883d123b0d7c851483d869620f43aa8b3a85bf0a5c357822f12ba28744f782df026a3f8a16fc25d09421c22073c2970d5e0b7c4fd8a01142226544d4895f12421154117819101cd0cd68498083055e3db403190770d5e01848258049213642149eb8965132a26b419a86b327b90276041806320ee0184825800f2126426c230908b0d12112c226849501390cd604182af1eda0184825806320ee42141a984ef066a41fa355c42503ed13be8498083055e3db403190770d5e017c80a804921361b743b4879b0f42427c84e829d0dc648dc117433581060abc7b6806320ee018482590852126017c80a8049052e4f5c4ad8a1b12ee426c36d8685213a0214081934485bf1b8c3b88740855f020c024800f2126426c72e8e5b08de119484c908b0d124cb4505844b089a428481586170a8e0b7c34d86b70d621acc83b909f214613ac842833520fe0a64055822b2096257c0338a11202a246c08580e501123f8c25882ae89d70c9c42788bc813728744f74083a126426c04d808311064d7a041d09301064d7a229c59d045d05ae24585f68107421404d88472126426c43b887d2146428435587b502d63db4041907f27b640ac1938ceb21160de45028a1b141a114c35b86b120ee427c1aa93a888a721f48508327212621dc85186ab08a641dc02e835510ee428c43e90a10f6a211c33f8379141228144ff8a1b13ba2584506865f045e4ea440986e10526427c45a879b0ecd114e9cb9335072713ac2f384ee8107426c43e90a110ee428c423839320ee1adc0414393884e1ed4355805d06aa4ac44b2895b132a286c50a8985102e0e4c2b5857306360c9c825902b006a4f2c96681e30ffd020e84d8877214621f485087b5108e08f411f93db069640ac1938083246a0de633f85390fad020e84d887d21420a4c43b90a30f6a1aac4238a09140a27fc50d891d141a4ea440b909f0ad615cc22982b32096020c04090150206004c07381d1034d05ae85090a3210a426c02884652682422c3448a0b20560d14193816b20fe22f41bc9076917b0d5494392b086f3428c84d8e5d266a492c84f82a7116e22f4626416b884e0e644c38989143a27fc496890b00f2042c088901506f23f8a04dd093013605ac9afd09908de11847b69235a11633ae01c8080935727fc4d5845482d705ac19a908b08ca3db44fac14101092696072873f9436245a19ad09b0dba1e6c84f87a1213a1b8c35387691cba1a2436d86690d664e0485190a1116e0cd433c865f13b61cfc50889fa82d7426c83f816b010a4f6c040902b003a00e4019908b1fc615b434d86b70d621acc83b909f21460a644d289f52095335e12e867b09424e924fac10326c20d2c9ea49a580b605341af822f12ba287447992ff278515b684d86dd0ed21b6c982866f0d0a428484e825d09424e344d289cb13ea228c384416b9eda426c232908b141640ac0b586b720ee1acc851907f0156412c34d80510d62427c14c822b12be284448d86890ada00fc7f1811119ae07440ee90150112038a66bd07f1eda1194845909b0d1205ac35b90770d62427c505902b0d66428c055904b0ada004c34d8051053208ac4b28995135a48d2055c051029a02aa0b5c16b1ed915b672e8e5b0896113430b854709160aba1a4d29d05b50abe2c093890bed02ae1af857306924d2a04dd0932136421415790770136426423784611eda422c01c80ab10d61b749ac807f0f361acc081812b05da427c8518ceb202a0d5414e8cd68157421415790772132426c357805d01561acc851856d256216764b28995135a1152055d085055e41dc84c846f1eda1184845909b0d1241fc357805d0daa02ac80a82970456256c50d897726bd02ae84c8461211611bc2ce8f6c813b14c4357805d06a615bc9eb92e912ba25944ad8961205628744ca8a1b13fe157448989c7130a24cc850819703322194002800b03a216cc1cb8645084a07fc0fd8103026a06fc0558fe28137424c04e809b278a3db29edc0350101026e849809d055e41dc357805d210a426c232908b0d12282c04d901527b61b5435990a3256225944ca89ad08aa15ac2e193e98aa617029edc6af00ba1da43cd87a1213e427414e935b8dc64ce611592378e8225944ca8a0094171a249fc409ba1260abc83b809b2096426c232908b0d12421402e82df0d66428c9588965132a26b40ee85c30aa6113400993f68b8740ac9fa908486f300fc045844d003614c42a9814b246e05ba16fd09302d74d6c84d409ba13611948458689210a4d04357805d27ae25744ad8a1d143623cc496890527d201e42269293007e40ac7f192e9029a15ac2b9800d2146026c35993db246e05aa04ec2af20ee1abc02e909b20fe0b7c7b6809d06f21a24342908b213a170c80a8297267208ac4ae895f143a28444d0891b14164e348158153006a006c04380e4a71b) (q (ReplayFast.packedGroup 6 0x4264344908b0a66039c4239085013a41dc04186b50dc2019422e93550ad6164c411882b0b66412a41ec09d20ee20f485186ad0106426c35a86e100ca117431c908526aa3974454822d00aa4054272909f117648ca454c83d2146039c4239085013a41dc041909b0d6a1b84032845d26aa15ac4b2895b132a286c50a8985102a0e5c45b8427213e0cd483f483d81061b8403293db06f2426404180e7213621c485093530d6a1b84032845d10561624842809d20ee4d5441e8039252e112c432c6170ac520f6850908520560d142b2832719e116ce02c822d12ca256c4ca8a1b138e26142d9839711ae2d82073c37921324214041909b0dc2019407390a110ca4d34454400b801603921bcd085013a41dc041909b0d6a1b84032845d26aa15ac92790a30d5a20f4423887d21421ed440b8a0f143a281c67593db211640ac1938378907b020c37080651079204e14b90148dc3027483b90850106426c7b6804f0dc22484007806f20960d4c4c490a307061ab440990990ae211ec2b492e92116428481586890aba1132409c847009e4ac44ad8a1b130a0e5c4b28995142a1ab443e93a92142427c9bc87b520fe204c3cd88d516b52626490800f0dc23db484d80830d6a397472d8877213211ec8458689089a112c30b89890b12163c40e85f7091a19b24c4c0831242003c84d8f6d0dc221dc84c847b21161a24226844b0c2e21c4850908500de412c04e907706a601ac4238e5d1cb6122c4c484e10ca617dc2a6902b068a0c9c5a485a9168d2626027909f09da1aa43198641045a256c50d8905130a4de41cb907f084a07fc081813b261601e2490c6e11eda027483b90852136020c35a8e5d1cb611742b593550c72248485085692146493c2c4882b213211ec8458689126240ac1a28327167d24c6021844d0896156c0b54921a10a027483b808321361ad422e93550ad63db49cd86e1108e013c43e868710e24264851847b2562422c4b2895b132a286c4e38a15120a261440a8079072e22dc46b909f0b6613942989015089a041401f8fe28dc3027483b90851eda020c84d86e100de412c1a989210d0e428449890a30706213c5ae4931a1361a24845847b21321a1484e868721421994842809d01061ad472e8583108220ec20e837d076a22b442f892d91462e6a490c08321361ad436d46e1813a41dc8428f6d2136020c35a845d0ad64d5407390a10ad2428c92784528ad3013c356884f279d039e041909b0d6a4ef204ed0852136020c35a807108ba15ac04e86e101ce08f411f834b1056428c49090a1125a40ac1a2832719d6428484c908b0a6615a2496c07127b5248614988472136020c35a86870db21da43ab909f0d4a22dc40a8745142627fc4fe40e78dc202747b680e71112426c0418071013a1ad422e8917905647b2073d09b0dc2426423d908b0d12020c038939b210a027442386b508ba18e472e8e5b10e2428c48b933509ca136c83f90150096042c073807906960d5c48682412096272c149875d0b1625f495285f7268a1f74913909c922f027484d887121461b8484c847b21161a240418847213e4d3c45b86a52136020c03886b508ba15ac40a8a1313fe27f492586d905261da43a246e1813a211c041909b0d6a01c422e908510fa16dc85086e11eda33ac9ed908b27b240aa370d09b010601c492790a3273a412c1ab90a10f6a1ad422e85790c7215ac02680e7213e1a9440b86e1142a422c4ca8a0b126e4e82370d09f2142428c3da909b0cfe1b8415786852139039e84d808300e24e6c99a84e501ce41fa370d0a10cfe428c3da909b01061ad472e909f11761a9445b8b6125ce1b8433683150f890276041909b0d6a01c4842809d276e1b6c34390a1107a426443288a9a7b6484a41ed09b01061ad436d86872142421492793db214640ac1a293f289df0c9c5a6409d9eda027484d80831eda114e84c847b26fd0b7e2d68b82813b426c0418071210a1ad422e856b249e4e74851904b06ae027483f9385266a1b74982909f0f42428484e87b5109e0aba04ed09b010601c49ce904b009a421492790a306ae1ad422e939b0ad6027433786870d0a428484e87b5109e0abc84f84e501cf405408580e6855f1a949f8409da10a426c0418071273a412c026924f21460d5c9cd809d0d4a427c272901502162154073c42700f24fac1cb409da136020c35a86d5210a01c49ce904b009a493c8518357273611742b5809d202a042c03c890f120a265450d8a15122e24c40cb800b01ca0a6c84f8749254a1ecc42a935c813b426c04186b50daa1da48428071273a412c92790a306ae11742bc939b0c7215ac72e8e5b09ba13942fb909f01ce027485087b5109e205c50989ff13fa22dc3a2409da13e421482590a306ae0274120925f10aa48aa073d0852096013485183570526090404e90a10f6a213c40b8a13141a27fc50d890b130a01e41648396813b154484f82c12146421472e92e50f5a215421388b71152356497e84110701020e84d9093010601240738847055e3db40308063209641dc357809d210a220c43c887f2132428c850856f06be0b7a19ac79b0db102761578f6d066a027484c433581060abc7b6806320ee0184825835321261abc07388470092426c43b887d214642842b982df8f6a205c4d58a12855f039c0418049001e424c84d846f08ca) (ReplayFast.packedGroup 6 0x21ec4408571214642843c6869f0ce61ed436789e31436256c5068813121e11742b58585102e412c48dc34b06be47b483b490f8d861aec83b931d213d22a641e884706d642647b68001210a22a42b5857f0b0616142bc85b72146412c34f804d06ae2c0423e93cd211601c4361823d08324c341c0831b062648ec815814d032e24d44e5898b26f122a61b590991eda22a4815891b121e2476037845c9237000416086c70d76427c3bb87af1619243e842800105821b1c825847d2116204422e86bf0d861aec8518383213e0d5c3bb87af18a9243635d845c91530dac84c8f6d10bb000472e8e5b08fa422c2aa804324c611342de86650cc22136308845d002e122c31991ca907b0dac84c883d0b06428c0008851161d20f67b69099000211f48458001161e17042a9827e90270004038806b20ee153480a4811800201c49969077265e42822b8c04f009a41dc825856d86da47b22a6c6a32675114e434800086d7424c1b58f6c86f31b049b3436b88e200020b6c27707a1027645b8d8c8107214400040058eca497a000c001010605b4825806f213602747b693db000a220c43f80810072159484c90a1205614dc583409d8002426c002887901061ad40b6904b00de220c84c847b21161a2436c845d0ad621fc85090a30f6a0274356884706d641fc3cd87a1213e427437188b70cf24b9a1b5d09b00020014441909901061ad40b6904b00de11ec845845d0b1618e49cd809d009e15ac43f90a110f2428c3da86ad108e153403c890f121a26544e58a1512c6204499d88b726dd0abe4698b6a82db000484d800510fe428443c90a30f6a027435688832132211c04180590ae20d7c40b8a15132a24dc9cf902b02da3db403293da82db05b483f80012136001443c90a3013a0d7c43f90a10f6a211c44190990ae2020c35a847b21161a2436c879b0f42427c84e8679055d05b604e80590002426c002887921461ab41af887f21421ed44238883213215c440b8a1313fe258411793710105001684d80830d6a00040028f6d0db601949ed902b27164c04850934d02da412c37a939d214642642b2884d18ed05b684d80830d6a00040028f6d0db601949ed902b27164c04850934d06f2027402c816d20fe426c04186b5000200147b686db0d0a4274332866f2602428436e806506d6493c48e416d800a3db4041806521364f6c815934d21161ad4229856d02d9114e84d80830d6a00040028f6d0db601949ed902b27164c04850934d06f342642b2885d18ed001684d8083000a412c037939d08a50016002809d2136020c1af90a306f2114a37bc07904ba243416d89cb12f9153684d86890106397472d854c86f300141a5909b01061ad42c188410cca1b6a002c09d009e000484d80830d6a4c049a686dd0db64284845866f0cca1a1423d909d21320dac002907e86d70274000909b01061ad472e879b213e0dac35486e3214608b43da89650cbe26544f0400581060014035901521364d34845847b21321ad436d8685213a19bc36e876900024c04850809d009e0de408582972146089c35687b512ba256c9df8a1d143610944ec8a0712ee0eac32f82db06361bdc42487d2800b426c041934d211611ec84c80010d6a4c0485086dd1cba493c00290a320fe1e6c84f92e5116e212464846e180de4e722d9c95b14360dbe4828078800b426c0028689211611ec84c809d009e020c92786e0800b0274027909b01061ad472e8e5b0b66428c356822d12b6286c482836f213211ec8458005209601bc22e939b0c72162c03c854d8216044480a8fe309ba00fc2fb84bf897e112a002c47b2116027402786ad045a25844ff893312b6286c48280831cba396c2b88197000a053403c902b0216044402190151fc6113422584b10ab615343e8c4e30bed0dbe04e804f0b66428c356822d12b6286c482909b01064d041b7809d009e16cc370d0a30d5a08b484d8083273a412c35a845d0af218e42b5934112c227fc499895b1436241404e804f1cba396c03c8199032e040c085811103a2053480a8fe32056137498981cb0bee18440fc45b3a136020c35a809d009e1bd48258379213211ec84585b300d6405414b822712b6257c4b08a1b142227fc482891b12661b822d9c08321361ad437a904b013a16cc49989ff12c208b411386a926ae427a1bcc09d009e020c84d924f06f201ac40982268deb01bc2c9845c8dc311ec845809d009e020c2d9806b202a042c14b8003800601e22d9d09b01061ad472e8e5b08ba15ac31c8589032e24c4991437992b6286c482809d009e426c041924f26820dbe035901501cf042c03c409da0ee000484d80830d6a01c411f836f08ba18e492b823d013a220c1cf859923f217745898b030ca6235c585409d810601c484d86b500024c04850823f06de428c3da823d05261b7436d93b30ed21d5c342909f213a1a94371874126ea27e2000d09b107a1a1c850837921321a2484585330d0a427407380830d6a1b84032845d0c72421404e907726aa397472d80010d5a1aa4851909f0b1220ac26d8c510bee228c30c8c588003426c41e868721420de484c8689211614cc342909d0cde039c4239085013a41dc04186b50dc2019422e93550ad616cc85187b5102e283c5098a1d13fe27644d08a0712c2197c3e8822d0dea000421e45b3a13620f434390a106f2)))) (q (q (ReplayFast.packedGroup 6 0x424c0418057202a04a40c4926500b500060c4800104520dc484c8385264108a6000805b04521b0c0c4806108ba161484c893700b61b0c37a90a30312018422e85910b1616142b680010d8e396c72e80390a9601f444585c302a624c400d868f092627644c284488453016c114858510c24262114c00120ee1a8c0c4805b00c2117435d909f10c2426413f885710ce4be483f834b05321ddc987822890af062402d806108ba1aec84f80010d46405442b805520fe1ddc987890e90c3062402d800108f224cc84546558caa1d0242bc14124c90dc602d800110da215c4309085214642842c986bf06e24baa148c0f700350a2e14583b7052115662ef84ec8a9700e43499297089615642a5816a91e7235c68b405b8312246c031904b00b6020c361823d27b60204042829327da40ac00e8033020640540a68fe30112039448c8a1d11e64bfa02dc1891236018c825805b00a6424c80a86c327f5246e825907700b2246c84c8083031201940008081007224de23c908a9237062402c808300021a8c1c290a306be246c83f92ed12ca26544f5885104fe24dc000491b93ea0622433c12b0109213604480e4907b006406543858b060e12364c68f272515ce20c91d088a725041d889d5132509fe0c480010ce619d485093152115020e00085730106219c84c4083907a15cc423800108a6421404190a30d9209fa3bfc99512c91b262ab833b0f7206148ec93ad07f21884330866324d115ce0009093123620f48498b0f03120004231908b0aaa498c94b868f1316412c84e93152142256c35086c920ee1dfc842887b2146228c2b9835f0f6a213440b814b141e48ec50e831b26e51dfe00086a108c6422c2aa926303124a5c34786c920ee262c825909d12b61dfc4c4498b806a01844c2807c8d93062401a86c8930b054c940801b017e187c4b0c48f09910d8e1b183d092b70624000866f0cea4df241ec001212611b484980012132118c845883d0002062498a827e9153122c264483d83124264000909308c6422c98a90a1107a22a483b902b0d4224cc825814d109a428c43d8b0e909b1ed42b9835f109924de3c686ce926b239c581493380724c1a48dc46d213122a60c4806321260004231923490bb18ec92f483da12620f442e909890c71ae4373866c90bb11b4000484d832e205c9bb8936907b40ac84281890002424c231908b262a4f9c8504811868a2bfa364c06301010dee1bd92088d3f17b42cf43978d8208ea1b5c48b09cd06267b6800108e21214849909903120124027804d20ee412c0c9c6c3242906267b6800108fa422c242909908e2424c1b5907f1cba396c0c485550086498c226866f0cca19843478693213a42840c9856b0b061614851904b0d3e246c42587b5102e284c4ff896113d24bb436790770ed601c4999909e832721342de418983123db4000847d2116121484c84712126064c2c2806f0ada117483b869b0d7e1aec851909f072e25944ca89eb13564284339884b09d71dcc367439780de117435d909f0d3608b4115834b053a4cf40d441939eda40ac0108189000211f48458485213211c4849836b20fe396c825814d032615ac2bf85830af2428c48d8197126627fc4b0890b25da01e483b80710d8647b411e836305520aac0af901509da04142498fe3007e006a0c9c18900023db4242909908e2424c23e908b0d92428c0c9806b265a01c480a90a120ee19cc2759310832700047b684712126062423e908b090a426436490a312361a7c1cb845d0d861aec83b909f262225744b2895b12c228744ca8a1b13fe23cc4f58a01120a24cc03c81930206074440886cf0caa1d040068293053a021c080901490231dcc00046c9800221ec35f845d00d64cb480a90a10ce613ac00086bf08ba01c483b86a300d640540078e5d1cb608b4115834b053a20fc420909f0c7e19943df84db248a11321cbc00108fa422c23890930d9a1b2445480010d7e11740358071202a41dc1cb84eb92b6286c4828079264a041434793931fc50e5e116822b06960a7441e909e83133db4000847d2116121484c847121260e5c2aa8043089a19840c4904b09c7161448e41899eda000423e908b090a42641cb85550086113434990a124c611c4849908510c6397472d84e30ad615fc2c1857921461a7c1ab87b5102e283450a8a1b132a261449b848b072a065c2fb831b0296187c0c444e39eda00042429099072e11c442e9092872f3db4000847d211611c48498485213242144318e5d1cb640ac01083970b0a01bc22e92f30cc21afc36190a320ee4ac445e84eb12b60c6c8508a1b0aa624142268447100601e401f848b0c3a3f8c4ee810509c640521cbd0851eda40ac000847d211611c484984852132218c825814d102215ac2c190a30d3e0d5c0cb8933126e24d44ff8995139627a450a898b102a205c1cb865711aa1b3a408c0011eda11c48499085205611f484584852132412c408845d0d7e1b0c851838306ae2c024fcc9cf137728844dd48638002218c42c90a121464cb42c186bf08b927be0e881fc927724ec21449dda51617dc0adc15b0a5d27662ad92d0938f0a7411549ab91024fa24d0c6c308b9262635193b092430fcc1e848a98106428a41ed3270001204e036837b25810dae0008f6d090a0daa2b8c0f900350dae7b6800121320dac41e88471152) (ReplayFast.packedGroup 6 0x9e613690ad13be3f340019011003e4c843d286dd04f24694441887d228a46bc1928681041e255c98482a7141612e48b742a7a28a42b48d78325102109e64ef8fcd26224b42136c2a704da09e434589df1f9a4b5c96891a514da45bc0228a0b243e087c22688af0aa60d0c1de831123c24b1c33686b5231611ac8cf87a526194b1e24686f094db277c7e6847708ca4b1a153c68b043a086c007804522de29b486786b7047a08fc96b92e5054e4c56186838094db1a2c10e8045235a1aa48b7800320224c844ef8fcd097224144eb822b05260a748149315233e131c089849d025e29b298ac7a502660bea972c9df1f9a11949689287a5ca462a25cc9df1f9a007c03c847708ca04148cf92eb2315000e4ef8fcd0006007401192872159000e98a914500061e9409f9321235a4c8c86786a9242a462c35a84d70db240a4345829d215a12e4115532589ae48548c55323a62a451400187a50d6e485436e88ab0db2462c42390ad0cde1a1c8f691af06960c941079239a4720e52990c9df1f9a013c02590cf04fe40a298ac0030f4a4c4e97691a513be3f3496b931188f64be2497c92f02dd4c365868b11118e2c4a25cc9df1f9a257490c9215231612e48d2847b24a345bc909c03f242548564ef8fcd242a119401f916e8973277c7e680231e623cbc328851d09a6133c25c84b70bee45bc2bc8683247e08340178015001e094c82381cb0195000e8cf8003219e258e4ef8fcd08ee11ac240916f2316469401f8689089a4d34038930c800746b44ef8fcd009e1aa49289029021a0a74115895f12c64bd49848002a4a3277c7e6847708d612048b7918b234a00fc344844d24a201ac986c5b7247d4bfe35a9300a5fb277c7e6847725ae4be6344916ea5ef04fc3d28300a5e711ec8d252ed91061b72975c4d720514ba635a92e791061b6a972c6e1234926964d28904a5af277c7e692d1234a220c36e92510f4a462c235919ea5a3277c7e6846f09024b1e8c5919f0d6a472a928c9df1f9a4d34928916f258311dc8cf521593be3f34235846524294ae63228200a50f09ec915523380ca4ee24efd23313bd4a0e09c808493bf277c8cf926d828602124efd01113be020480889f5222e00e401b916f215a0a2c12c926c93bf27d488b811500920194031805f2316433c4ef9028a4fb1b6c35887aca4db13cc24e84c71841496e1a98b00a4af21a48d5524d80520964106402f805e0c8c107524980b24ec2922c695043d48ee2ed8598a46f03042635235806e0202919c135010948ae345821ca44f148c9c7521b896e467a90ad19f22de484e3448082a41300cc03e52038d6e1a2c11f823d043e15cc10e51f78d2e087a8ecc259146947461618a34a3971e9436c51b98d2e08728d9c1450109428e505916e80ff019403f50a1806e01ea497c92f12a92ace25b851c899b120c91f91aa898f131c2ef84cc955f2acc55a85a3155d0ace159924ca13f1f6c336509d882210ca495c96b125527a6186833e92b71b0411e4817902e256c4f4509b862a243a84cc24f0cd9424e2f285ed09d9422e0af801aa10b17ac2fa84e8a0ff157422750778c820782046c6ef011a0942825c6a3143140ae0e890158c8a07ea36bc6b10d0a1e4c36b4fe38f36285a7b6c48b0985397620e83d09cb719140fc4e598c26164272bc1bf0401345e2d18b0899e3491c32981fe99d7072c0c24cd78c22130a62cc9d7045931462aa844c9693190420d81e0944f1abc14b93d2801b00340b74a2180722876344844a9437217c5234a19852e272a509c9e30d9d284635988790db5023e04780cc941f1acc43893e2941b122c2624a098d1e22a2503c55d2391280e032923e9403190c0f049ff8c6a194a4fece571cb217da4fdc6850f261b624f5c87d0acd153602a854c93c31a8c11549df852e022435789ca93bb223c3dc888c93b71a3c22549d58f8a19b24e9c5e50bda13a24e5c0e525ee08aa4dac5db136927263198804801b24bc00649b781be23d24dac5df09d126c61f091b8917b013c45e49af80ce486a4d5c89f2365267e35883348ad30d542b449958ee2335a4c9c04f2675264644c9282916322c493a498fa3f6480a0e2c1b10389074e0d981d283b306cc0ec48a79122229a0e3c1b1038d07260d881c8838306c40e041c38362070a0edc1b303b5075e0d981d683ab06cc0ea48b9912622e24a1c99f1285262e4ea89d2931327544db48fb932a23ea47cc9cb11f1247e4e5891e930b280c4da49279406249a4c0ca19130123de51088f692cb28844d845d9944e17620a8ca2702a1256e4ff8a1292272874489448994361222477ca1b11dd197e4f0865e9283277c32f493793b6197a2ecc9c90bb112264d784888763264c1d8492b93220ec247bc98f076105464958150801b23dc00648ef91de003247cc8f9001923ee47d800c923701bc979491980ba4d2a487c89d257122fe33e92c69177226c97248b38c6a4b5a457c89924d922b6036925691571adc92d486d80d249220afc1bb02bd1f1644e87c490c3226c45d4857913622fa0e7c1b7039d1bc644f86f08deb226445745c3913222b22c8c899115507860dc81e08a972264459437b80da0dea002c63f00090e1635f86f486e301b49a4427f80d24e5a114c41d24f9035644d80d4831301c48fb4083896e112a02dc3c5077e0dfa000c1890002)) (q (ReplayFast.packedGroup 6 0x241c90c9287242a42b2972c00313be4b947e6528793be3f3482380212052012c0868079120e244c129827b202202240568495093a487c8b75215864608228d6c6b10db12ace8d2916f0ca22aca4f0d2d113c2467c96b9117208e1e744ef8fcd004240a413c890513ae0bfc149928684f3277c7e6804b000609e40829011242a46b2943c4b3219e277c7e690290096000c943822aa5af411c4ef8fcd0966433c01090290096000c0858079120a275c99d92878d5e46b23cec0030f3a1e6488b92d72355278682389df1f9a002c8a280212052012c001810d00f224244bd89e1250e445c972c79b090646aa943c7690966433c8148297268527864ef8fcd208e008425990cf00164514814804b021a01e448289d713c246ac9729117052e4a1c99d52e593c246ac4ef8fcd208e008425990cf00164514814804b021a01e448289d705fe0a4c1159287844e0d4c83a86af09024a1a4f0c9df1f9a411c01084b3219e40a4025810d00f224144eb92d713c2445c14982fe8017411c00592d1a5a246aa256c69709594b5e25990cf13be3f3401090290096042c2d9854c82df1e648cf400b93be3f3400590ad00061ac40109029009605bc88b810b25264c048d7416f80061e6c989400b8d16002c96b9116801740a425990cf052e277c7e6810b0d1600840258079120e24144eb873f26761abc8c592e9234a002c91189df1f9a0084814804b11ea0224808803d043e0c6c19c816f0a6e46ba949c68106524cca259d327235612cc00186bd25264b92408c04110214bce34486d8a5274c9c8d59293228a12cc4ef8fcd08f61b7444191a4a5274c9c8d584b313be3f3481492fd222e042c00186bd00964d24856802304f2241c90c84b9235e4a4c9a2916f06360c8c3419047249a4bcc6759010a6934c9c8d584b311554a4e344934506460c9482391af0aba4a4a979c9df1f9a155c979534593be3f34011810b009601e44839219097246bc343890b245a1b544239364a683242c9168394a67b18fc42b5333841e4cbe4ab930900f14c9e97e911709661e345865325807e1122991c67724994c8634b8045089d12ce00186bd096646ac3cc919f264201c48c589df08d63f32259c0030d7a12cc990c757047912ce4ef84b31f994c764bd82daa62309441e846ef8dde094297ec0030d7a4b448d593350f3601c4975918aa5f318fc85152eb93be3f3423292e5a5f21b62968c00313be3f3424184712407467c8d6c4d52315428e20e8856896701c4238918a867b010419e9244895b01142264003800646ac8519075095a42b433b92d0895b277c7e680032356120c8cf8471231612148d2847d22de3cc47978697243e011425684b3089a151c26985f6a147428c80880032356277c7e68483233e11c48c58485234a480c8d684e30d86135c8679029009e0a7404493d104814b468519011000646ac4ef8fcd0906467c238918b2406007c026807913be3f3400191ab08fa45bc24291a508e2462c241919f2146404400f8f311e5e241c482921913ae083c96892e525d6133c2bf52eb8966153c22392630d26411c19491aea5a3000c8d591ad00e201ac96852e593be3f3400191ab08e2462c241919f235a268426b92d1a19e0904814457f8afe15e42fb520393be3f3408292eaa147000c8d589df1f9a120c238848508fa467c8c591a522de00fc25b8083243e112433786610d2642b4298855509c646bc011904720ea0ca40a6892f925e083a503c4310401090614e89e0810f1554931400393be3f340019117010e090408b8111233e4c9480849638ca216f2120c0870006445c8d689df1f9a3cc479782412316014490a846f08ca40448d2916f003e282c8238a07120e241490c89d706de433c35b806912c642b412c924d04121a0419191af26024512503c9df1f9a404400f807892c7011490144cd8086281a041c03f0105090604389df1f9a135c8cf8241009a41d4136c6e104d909060019117235a021c26b919f0efa01ac35a89df1f9a3cc47978963208e008403c89051212275c9da897b06de433c266848108ee15ac8d2916f0dc215e434490750e8a05340cb854f06961134120803f008a0a4c80890ad14db096416d4963810e135c3e8d19f13be3f342408477214646923a2c4dd0fa10dbe354931c854f072c09192ce810f000c88b91ad13be3f34814804b0536042c153914506de275c39f8745219e1adc07280870112404490a918b00e247b411e83670576091c53681cb0076032c09e8963233d29b681482a7228a277c7e691ad0006445c1b789d70e8a433c39f804b02160a6c0728089202248548c591ed069601c41b89075276a411c0a681970ad648fa1b7c2a7228a29b44ef8fcd0006445c085804b06dd29b64ef8fcd003a008c01090ad208e20463458743866e087a153c9df1f9a0a9c8088743003a008c0128021215a45bc823868b141646942408083233d1d16354899289730c9425c47438006445c8d6829b13be3f34085804b04f224244bd877b268519663a186590e890a9e4ef8fcd0006445c08591ad0536012c00f8089134a09e64ef80791f99000e4ef8fcd04f2467c001826d89024692001c00304f20a9c80889df1f9a467c089826d215a007c9908a0b208e4bf4235914523160c8c35a8079260a241c8d7921909731a0410742a7a33e277c7e6847722dd) (q (ReplayFast.packedGroup 6 0x38646e594078072132ca018ece9c3337d400e811114ca22fc4a98957122a4c246fa8111280e04c40738e18a80f37d4780849f280b02b40038078a6730ee41e5828d0bea06ec2f181bd2452132c99c93fb9d9e37d4250825d16394ce62f185f5037a06ec91484cb27e200dc1dc83cb051a1b8c3b893fb1bca365499c8ddf047a1b0c2328de8a7f709749fd940389423082a00c6b727ff144c3d553fb84ba36cc9fc8e6b047a1b0c35b8ebb08e23b1a9fcc29918354a7614c86a9009e0b6c94e822aa7d7160c1c0533985321aa402793389d033a049f58df29d03096412e8e629c37386c14d82971d01386e2fa85eb0bc617c46ff82991c354fde73582971c094fd69fa849f093637929facdeb09423afa9f9c12d02014fc60dd81bd00354fae12d8ddca7cf135c6f449918c320fcc4c853dd8672086a9ecc0a7038d4f5e38687190cd94f5631e882b034216629e9c3f90c424e248f787db276d4f4644f93cf8dda17da0bfc17f0fe215929e2c19b033e006a9e1c59b0b3e148c2e253bf849a0aea9dbc7170e1619b29d9c7e30fea19b29d8c6250c4e351a9d6c6690cc220029d4c60127394e8e34984cd089a09ae06281ce84cb09ac1d682648d3f18e434f84f0a743142c9d5539d87c2027c0e3539ba2ae3ed42329174a6d71e549b5539788be11dc7c653938c361fa49c4538d8cc2199c39987aaa71715fc274538987f21bd296bc62125ad4de61ea82c326f1125e2e984970a790af6411863b10ad0ae615e83bf05714e1607a875705da0aea9c0c82311754dfe4118004a6fb01ac22e5379848a099a9b8c75526e14dde20e8840a6e718d49b8c42124194dbe30991eea6cf1f3c19653618a56057a9afc45910094d761f691eea6af01a411c5355858e091437e80a704cd4d4e8f68392a69f0e144d0837ea69718ec93853498d2208729a2c3e113c21f3c4a18a2325c94c7e334931e86571efc297425584aa0caa9a1d31305454cce31f9270a6631a4410d5327904a215a989c94d12e94bf64b782a2a5d709141638266a5cb1c0430488a6a5af0fe48f752c18a264b02968c75525b54b063ab80f509d949fe0b0853ca4af1fac37a5239892603ac04b494191f22502911c71b0e1e19b290dc61307ee18d420e91ef10ae4834389919ea3570fdc8d540b1817202c400d52038bce13228e2c68f089946be1fb86130de9260e4c18948a357184c867423b8d7a08ea8d2c75508420adc03482baa33f1ae493449bf928626fa8c5c2870d22087a8b7c5230b2d451622b866ca22f01a400d50cf8e3e47ba856c72101820a3283ac6b91075411e1a39029878a0a22808c5230abd3f361df82889e6317442534a17814e285a559c5490bed28ae182898c942f10dc4f089c5938a12924f0c3db0c06029c4efc169039127164c2893e936f2714515490b8086276a3e8c68b04351e7605180dd058a076493f858b924e252a2adc683249914ee25c83252471039e02580e689c3019c8e244bf8d5e08aa259c8010ff60c3449043358dde0f420b7c51f0a75002e31a88568007002c00189df1f9a13948c584712356000c35889df1f9a11ac0b792ea85671a5c041426d80d20aca010cb951736231c5ce400b801645bc00189df1f9a11dc23292028017002c4ef8fcd0042404413691a5141615548d584832436498a13cc98d12ce099a136c0212022002c13691ab24261f42136c9df090a3f32010d2d113be3f340058a0b234a0084237918a82e31e6436c40218d12002c021844b0916002c3448043089a156c225800301321354264400b8966433c4ef8fcd2052012c0018f311e5e411c010800b228a05c4081807904f241d4136869b0d5e1a8c8c591ab00de1b848d2847b22de1a2448684d509c2136c2c585f7097e0cd40a444bf807e12fa136d02913be3f3402584b3219e411c0108171020601e448289d72676445c136916f028e4b02136d0470966433c4ef8fcd004240a40b8804b020601e448289d72676445c13691ab0d12267c001426d8966433c4ef8fcd2052012c823802102e2040c03c890513ae4cec88b81470906467a0b8d04713be3f3425990cf004240a4025925702e2467c0868079120a275c136933b0456445c14992e505f509b681489df1f9a012c25990cf208e0084005914502e2467c086807904f241d435786a3231609b48d54279920a4ed44eb890706a6053411389b7266105c692b904713be3f340059145004240a43ce890b020a40440b88279235611f42428ab29217411c3ce925713c210944ef8fcd001645140109029009601e4485922d244642b4928916f142e0e6418d8327235e4a2634a821a942f000c423928923561a2c50b528993be11f47e652518d2e011410e5223921648b4483921913be3f34010800306464a24107839923561a0c42386b125c645ba0b8c9072432277c7e6802102e242b41919289041e46ac341925082e3241c91189df1f9a008401e92d722de1a5c25b822101a2113c18d81bf0a6205c296bc9df1f9a4a1c345847d23554a1e01e821ca4af2784823800b228a40a4943919f25ae445c5198253084a277c7e68021020a404413d90ad064648544aa8957245a4c241cc827924ad4a1e12989e1084a411c4ef8fcd0966433c01090290096043403c890912f64a1c88b829705ad4a1e82389df1f9a0084005914504a640a4025810d00f2) (ReplayFast.packedGroup 6 0x2b4488891509aa268c6db843d1c3223bc29085d90dca1222660c3b907960a349f882d9000e32fc170825d003a1c0c6d98203008622fc26a8db71c3213646cc8089020e330270cc0571bff13646cc4cc19b3a0ee41e3894f12a623bc48a80a902ca058c58f8b170aa60d1a65fc2e10bea178c01c84cb197e1ece0db81b90f6532fe01c825d18551ece0a186ab8ca207e2170c5f50bc6365401c8037006a132c6f28e8105c237bc35587b318574fd458e47b38d6237943cc84d51bd21d042308dec8d5737646ee8de50772178c1e385f11bee0d1c2b386aa8e831a1c43e86d485c311d46f584d508c637a2003c2d9000e1ecc6f481bb037a13546f582e1245211dc6f242e1800e37ac08b87890f6637a403a82d927e200740db81b91d02377433e874112a625ec170842509ca05240fb47b3800e0b649f883b907960a342f184711bde1ac4232846b08de37946f58ded008a1e649718e8110fa152c6608df68e833a041068ddc800f0b649f880070e821ecc0288111003a11c42328ec7008a3984543d32f117d1ece00e84d51dc21ecc48384d901ce38223d9c5f5037617ac2f185f1037a486445f89fd245211f475d4741800e0b649f8801d0e821ecc24f93f51df23b640228001132b4c8c4ab930909ca039c70547b38e8217d42f184c9000e044412e807505b20ee41e5828d14fe0524543848309ca3b823a0c5f50bc61324003825d07720f2c14687b30e821e243d88cbe8f67127c3a0c4711df1001e08882d927e200743a0867d249a255c98487b3198619f492689572612254c48a811104ba007403c8007009602b424f8c2a8f671d0416c93f109aa1e644ca867d249a255c98486b1022200743d98cc380a201e2660c787114633223d9c5e30772152c33e924d12ae487412e801d07960a341e08eed1bfe330444184330f663aa2660c5f50bc64b8c2658ebb094210f466087c9198537fe77682030772178c1e385f11dba11ec75d8043068e38a42b183290a6e328a4cac67d249a255c9848953122a044412e801d132a5012665cccb1db2120476e4ccb88d611bc77a4995803a0ee41e5828d132a127c24a867d249a255c984825d24ba154c4f68ef501ce11bc615ce0b150f139476c49ed892a497435883b90bd60f043cc92e310fe21c4939843310ae1e1c6648cb31196332a4cac4a10d0e1ac412e83b907824fd43cc86d510fe10cc75287b38f0e109c659474184ba0b641dc83cb051a17d42f187410f0e309c3cc84c90002127c610474184ba0b641dc83cb051a17d40dd85e3037a48a434584cb0e821ecc9ee854b184230ac9fa86fb0f32309a3d9c25d28063a923a0c25d07720f041c48433084e307a37bc7b311e11aae29c832919450b661e582d905264fc400e83b9051a1aac37b89950e06096c33e820d129e254c4fb89f10e82372c01c8ece8e831c0c33e825b05260f2c1e086e30ee21d0438286a713da00e49fa91fd1d7527b61e583c11b2a36dc08a91fd1b7526561dc83cb051a0a4c37b83c1057617d42f1843509962a1c6ff86e30ee238646ca8115132a36ec4f691fd13ee4e1c6db4e198bc617d421a84cb020606dc0dc80371d02377408a84a1000232fc28781f89bff372c01b8e64950f19ec00e825b041a253c4a989f713e22a1ca018df4950f19ec21a86e30ee21d044ca87050d4e4f9c9fa46f7803a1bdc3b88a871b2a00e401b8de51d02377433d82db041a331690c8978950f1dc412e82db12f2026c90c8995117e1c0e381804500723692381cdb3006e395237bc5f50bc637d46e5825d280d1aae1e583c105b20aec14993f1003a1bdc74086ab0cfa08344a7895313ee25ec381878705b51c0e1e583c10526045c0888deb1bea47f437187710e821a9c6f446f787960f0416c82bb27e20ee414685f50376178c0de922909961bdc0888a868def06f40dd92290526007438193fb0ee21bdc543cde508ca2a1a381c1bd037648a40288007150e1c0c7678ee908ee135c7804a879bca37a423b84d71bd51c0e3b8825d05b625e404d8913132a02b475d84d727e91aae00e85f50bd6178c2f88e811bba3994088877105b625e44be8913261201e40038051015a27f424f84d700010b669f883b907960a3499c8e811c321dc416c86ab0e0636940888a87253a3932543d33905b21c0c3558da502220ee41e5828d27e238643b88e81184e08f4a008a648e0719f435582d907720f2c14693f1267238643b886e31d0206f40dc88bf12a627c44bd87052816127c3818dbb27f23662381c6ab07720f2c14693f1267238643718e810ee219f445f895313e21c1424f897b28161c0c08882db05c20a646ff81111d0217d42f58a8724a6139a543c3b907960a3466283b907960a342f583c10a2648344658a86998b2a0c28888e3198937fe0de81b91bfe39cc9fcc13102011aae1dc83cb051a4fc499c8e190ee23a041dc83cb051a06f40dc93f91836309c6ef829b047a375c35b93ff02010b661dc83cb051a4fc499c8e191d0250246ee867d00721dc4371801d036e06e4106895313e225ec38293f527e6375c14d82db05b2040c35553f3837a06e49f954098bc617d49f8803909960ee41e5828d267238643b886e31d0206f40dc94090cfa22fc4a989f112f6265438293f528164fcc702540b8536041c16d54098072500c72a4e199d0217d42f18df51cca))))) (q (q (q (ReplayFast.packedGroup 6 0xb86094810080af4fc417080571d32121423c8dab00723a2a170c0571d324fc46168a87003a3a5c6f0800707960ee42f18c991b5611f424184711d163a4c7478045096a0a1c72784470aa6268c107895726120b8433386f50e65326601c8e8b08ea1ecc7494c35837606e42c281a6985b19d433b8e8b008a393a615c211050d2a1e9f880571d32001c34786910d1a3a2c543847d1b552fbe0db81b90206044c3558e92977302845d54a879d42393c74583b90bc60f1c2f880351c4629fe2b383470a720ca462049ed8d1e269625a844a934715542a98e2306523a8202bc1bb037a015c00d49198e821bd23e8c7e90de916762fa85eb0d621ad4273449f8cce1cca02bc0070d0a015c055c7932359015e0558e9700ae3a2c24f847b1b55127e0558e9700ae3a2c00386850bc617c401a8e230ac214d424f879f0b3a1bde35b86d88b3b3a7c1e583c11cd20adc9f98e01053a30d224fc0571d1602ac74b80351c4614d42f885e30ac237847499291093a31a2055c0571d1602ac35a8e8f08ca36ac3d9845f1d2502ae02b8e8b000e1a1405580351b5611dc749879f0db102ae00389fb00ae3a2c00380ab006e36ac0b2822d08ee3a4a116c6850f3e1b520b2ce9f1c463a2c1dc85eb0782178c1e385f110fa21dc4418ea10ace48347518e87068614e445b83271a1d02ae74f8e2300ae3a2c0038685077217ac1e085e3078e17c472780ab0e821b5475083470ace21dc29c8329241a3a8c45b8d0e8157015c74f8e8b000e1a146f085eb07821e7c9068e932522127436d8c7310ee22dc7514057803a001c3428de107960ee4022803900860a1c7278dab1c46015c055822d1d26044c0b28e690db6211c43e88831d4208fc743834b0a7505960b2846b1d1d08b61dc85e30f3e12d43a086f50e61059602786e1247e493c71d856b1d46053416c835f27de065a055ce231b5606e434d86b70d6a1acc7348e8f1d46013c0558e3b02ca15ac978834b0b3a24620b2c1bb0372069a02bc0391b563a5c02b86b508de3a3a02bc0391b56010c2f185f100ae1e7c25a92e324ba1cc43f4856280af3a5c2408e92800f0ee41e5828d27e2001c74e8de100ae3a2c0b28045007236ac00e849f1d3208b4353c4831d2508b674c8e4f117e255c9848dab045a0b8433ec4711d1d0b8627182e0845b3a6472788bf243227944a789d704be19f46d585eb07821a6c2388e8f09aa1b0c35f8e9f1cd23a8c461876b009e08b4616880b0d9d127e0228e4f1d3a378445f89572612253c4eb80431c4600e46d5801d07720f2c14681b9093e1f443538e8f0d6e1acc7348ea3123202ac1a592f11c75127e6f08e9d1c9e097c71183b907960a342fa85e3078e1324749925d093e154c750834706523282353c6891c9e3a7445f89572612253c12f867d1c460ee42f183c70fa23a3c35387990e82152c75083470652228c65646a79d3a17d42f585e30be226ac74f866d0dc61a9c37b47d18dc20b8626b8e3b1c02041416c4165807236ac0228e4f003a3a5c23784811d1e3a4c26b8e01009604145434057800e378474e93f107720f2c146805704be393c01b8dab02ca11ec74b4165806e36ac0b2847d0fa23a620b2c0371b5601041dc83c7042e11f42328e991d1e1ad4974834308f64c1474b40578bc617d421a84cb000e378474e83b907960a34a014007a7e2001c02b8ecb02ca371c170867a8e13045424e8a7e8cf73b9433d8e15025a117c77e412d825a021233dcee509121184290c7b31e1d122606b908485c3001c1dc83cb051a4fc402b8ecb02ca371c01b8e810bc617d42658df3091213541708efc8913001c9f881651b8e00dc73183b907960a3402b8ecb1be6156c4a98915003a3a0401a8f270782178c2f884891dfa135c8fe8e150f660a6c3238561086e3262244c5e30bea132c170c49d1639059600393f100ae3b2c6f9801d02ca11f478c41659d960444232847708f63b9477e8f0f0d6a135426b84e31e4e385472480890536012c4d282d880af37cc00e80450072010c7408e631b8e38c4088805702ca3c3c16c8e4905c23c6403c8471009e3b940c98e7c85c3007416c8e490dc2330c77242d9809a01e20b2c0e708de120470a8ee509ae3bf202bcdf3120e4864106820926464854337868106363c6475b8f2b10fe015c787846f25fe3b9202bc3b90aa6111c4578734800f4fc41dc83cb051a0b6400384890a42178c01c85f509960b8412e94030be2178c01c80350ac2097400e87031c4e30ac33e825d09aa3aec926894f12a624540a184d91c0a0224083805701522a040b288ee8a4312241dc83cb051a4fc416c800705c209746df852109aa36dc33d84a11b66010c384891188da370a384c4950bc617c492e89ed0ac519ee00382d927e20ee41e5828d05c2122429084d51b6e36fc12e801d08c21c0c45f8953122a37fc323c089020e02b2290cdbf04ba0ee41e5828d0bea17ac2f184c91b76127c3298647197912261dc83cb051a4fc416c800705c209742fa85e3197e12242648dbb0f12127c08a8a7f029214843818db30cfa139445f8db712a611a44f88dc30e1249742a988a31b9d1486272845f1b6d122600383b907960a349f882d9197e364c2d082e104ba00742fa81af036e178c0dc84f3198210d433d84a109962ee45f7865109b232f46cc86290c0219240448107139a) (ReplayFast.packedGroup 6 0x246439641939b863be42358ee0815f01440548057000e0f2c0dd83b9037a19544ca8def1b863be46ef868f24520a1c7308259015e12540de81bb0036010c71792291cc20ee41e3848109ea26842238f0b0aa616d479083470652329a057cdef037a06ec9148e6104b2006c0218e2f19823be400e84811e16064c722804d05b24a4c4838f21122648642a980af041205a458f4ddf815201444ca8dc31d8e11dc77c49958caa0144003899519a71a1437392a50f261b0c2fa85e3078e17c48f692f30dae207c26287c50fb61caa4cac0070d0a19542f585f1132a15b497483790b3248fa544ca891d8611dc77a4a8988f6120475f499580a217ac2fa84ed037219541dc81b70782178c92991ed01ea25dc329843303f925e62f585f10ada28442cc497787820f1c92786e1070119560288057079606ec1e081bd132a2a246ca8dbb1b4e04546ef82b71b960a64354877d19a648a46d2802904b20b6c4bc8977243227dc32a820c99a7369c6dd8d950bea0f042f183c7098a36cc239849d1b7e493c3708dd3070e36841af8cd29bbf265435a8e6898b31a141e385f10dce1b5c336887f10f21f12544cc591bbe01446f58057198206ec0de84771bca48a45448df70b6637d262cc05700a233044ca86b5000e1a140dd81bd003e3a1c9148c591ce6393424082591cee282c3708e211c6e013416c9293120e3a1490c874110fa154c104844706361c7439a4c5980ae014466089950d6a3a1c544801f009e3a7c78084811e22493c37080791e6e392c48286ad06be3162544c9950d6a2a240034e9f803e015c0288cc10b653a1e00f805700a233047348e870b663a7a536cebf1caa1df45364e9f9ce611dc73545b3809e16cc1b74e879e0211dc7674e6993f6001a64cc7db0de92a263c992f2932b01440548057079606ec1dc81bd1bde370c77c8e790222265478e84771d8e48a41438e6104b232645324995809e04440dd81bd0efa0a641b7895f12f60b6c12c84771cc248a4763490989ae3842028c05701522a246e18051132a135c6f78e1101123c7414d804b0222007c07292f51212039a028c0a915123b840548a891b8601442328ec680a3015c6f78007037606f43479229096a006c0218051198611bc78540519c5e39840288111003e4a4c7904a89951226542fa85eb1cd21ad42784e69800e39963cf8e4f8d0a1b62720c6850772178c36c86dd0cce21f437a872a9bff007c0128de4951306f41dc83cb15120a1c003879f132a0f040dc8131020222ac15b4a899bfe2a240db81b91c4714240fc4e198bea17ac2784a898a1a37fa53eca89151a29f41638aa4951b0b0c1658a82951329dc54682d1151137fe003879f0d0a1cbc33386d8815b4a340564dfda38e08aa4cac0070f2a265434291ac9bf337e423784651d8537e675d847b1db924661dc85e3123137de011801f1bb926560038995150e02a46e18ec71bb3119426a8ee0932b02a4003879507720f2c1438691037a06ec91484d5132a46b46e14995932a11948d68ee0932b46b476340a9800e0f2c0dd83b9037a02a44ca8c2d24520a1c5434c2d89aa333c23e84711859333e6db8bbf88c636ca4cac00701521b9c02b83cb03760ee41e385f1037a32fc3479229050e26546ca8da51b760964014932308d211fc4a98db71b7e245435d84e5121a36642c18647092a19b422387330fc21f124cac1bd037632fc91480a900ae120c2388deb261600044ca8ed8815306ec0de80a9177e48a465fccbf08fa120c75f4cbf9b7611d46d94bbf8152015c5df8d951b9636946dd87770d3a096433b932308d211fc08a8953243236dc6df897b13ca0b6c36782991b4e26842c188511ba52efe242848308e2330477a8deb26163c040008ed90eee0964991895312ae25ec98482db053239cc0c982d91c8502a602b800707960ee470c82871c46121423e8471015237b46ee8de51bd2008c34784b51216111c26b8dd90aa632fc6eb8df700964a4a054c3b9078e38a40548e651e223b3c12c868f096a242c2238e330aa63ccc47ac34706523072054c4d70eee2efc0548e5f11ea383a5dfc7771caa23d470240a98eee135c1dc83c70d1e27b425a8043088e154c1a380a91c3a37e447ac25926463314a0540a98eee0f2c1e084d70576044400f81b7015209646fe808900960a6c52780a7199e23d46ff4a4f949e144c5df40a98eee044400f8e41122648649918dfd0112012c14d80a9192a23d60b188f49c83044400f890712f20b64a0582db1bf6064c70d4e298222007c2fa85eb0bc617c44fe8ebb1dd23b7412c867726461a3c25a84470eee1a744a989572432154c4bd930913ca3bb416d82d90d9e212c14982991c823bc44098e6e9c47386402b80071b2a372c6d287770d3a096433b932312a648644bd89e528161b3c6cc84d71b6e11b42318dbf1b661a3c25a84470aa6216c6e74e1980ae0f2c0dd83c1037a48a470c8d951b9636cc3bb84631b6e135c6cc82bb020e0a6c7118c389c3306f40dd922900ae0f2c1e0847d08e237947678ebb02221ddc26b82bb1c0a386414d8e238a26299a70ccecf07960f0415d8e05053630e26ffc90700f12a1e3478a869987154c2234cc1822e04446f54cbf821604446eb4cbd82621aaa650c5f50bd6139a64cc4e5029130b626a8eba8fff010c3ff4a87896a4daa4d1c6e72549)) (q (ReplayFast.packedGroup 6 0x14402481b91b4e01cc14b86af144e03941a592f5035226a4460423588a2035c2fa85eb09d201441708da700da36842b785a10bd617c422885971b2a36ac1e583b9046a0a6c6e589130f2a1af422a46a18dce1af41e083c70d0a316436b92a5103e0e0222ac46d132908d602882e11b4e01b46d0856f0b4217ac2f884510b2e365404480d700ae01241e583c10e1208d415d89190f2a039497a89a908aa1a844cace4f1b8524662b78d951b560f2c1dc8913851a371c12e8b208f3309649a48da48e1317ac22880d70bea13c448881b70b4217ac2f8845100a201b42cb8da10ade2ef402b8a8b1b2a0f2c1dc87990a1a22ac6718287014e326a170c0511b561abc6ca808900ae012450c405780ae0b84384810702163652384c2e100ae040c02887091b2a375c660806b122637a2355c1b703721aaa489c1b7037211bc3558dec8e130b8402b810300a201240db81b9022a04446dd8d9900d601a40338db71b4e36840fc86511b7e15bc48989ad0efe1c22489cda70d5e1152384c36f0e0713646e542e180ae0144030806500be1c0c38487b305c237a40838e088e131c246eb81151c151c26083810f1bd51c0e6ed81071bf50b8602b805100be0b842b7805100c217ac2f880650b2e2c22170cded020e383a02bc10300a20f2c1dc81b70bd60f042f881b91bc2015c7008105021236ac749806100c601943d98e3b056a3a3c74b85970ade07e41708ba5013e02845f88c0b051a12d490542e181ba2cd202bc05f00d636ac7478bef08de3a5a028c2e1000e014409680568a6b1c0c29a846308f23b72381cebb1d8e11b4761453592263b82096c68f0072269202bc3b9079601443848037050e04b417080570e0600d43d985351c4e11e471645358be2178c01a8561006e2bec2ce82591bda14d45834703806a00dc03a81b70bc617c43818ddd1c3a1ecc0a18e5f0ac214d46118baf013e29ba384c05100f60b840a18050825b1c24096491388c23c2a384c7091bde015c02882e109b238440838143132904b63848def05c2014402b8913025a24624cac7091bde014402b83cb03760ee40de801b006e0a1c8ec8e6092330f2c1e082bb123104b6028812d05c1246617080510bea17ac9f9925309e1244e78e83cb078239e415b829927e63844083814314cd1c261708051000e17d41e585eb07821a143cf86d90d621adc35a82b727e613c2170c00705c21c244ca891313fa3be2489c051037606f448c89951bd6015c170870904da382c08386bd047a0a4c0288df71d7e001c37385f50bc613141e583b90be20a1c489800126464fc46108953006a25ec53b84370e5e308c3468566932b015c4ca82e100a237dc38486bd047a0f2c0dd83b9037a006c01b82870f1e11d43ab859d184d265600382e10bea178c0288df7098a1c244fe8057132a0f2c0dd83b9037a3b1c24e801b006e0a1c7308259163927f613685f50bd627f24cac2e10e12001c2fa85eb04da26546f789fd99a613a24cac0511bee3792384c9fd0bea178c02882e11bee131402b83cb03760ee40db81bd132a1c246f58f011df21ddc650925300360a4c01b828700024c8c5d58c2112a6028498e470980a206ec0de891900ae014417089fd132a17d42f18df7098a0f2c1dc83c1050e32849298293057637d408a8a6d01ea1c22536cec71caa3b3c5368cc5264537d66f78de588ea37924cac995122637dc2ce84751bbf37bc12c8e6093fb014417083cb07821adc11e93ed0575244e6f58259000116766fa8de485c301441e583c1037a06e471b859d056e0b822cece371c420ee41e58ddf050e244c02b81bd0372392c65381011bd227f43ab8115150616743c78ee09c9738dc094805093fb17d42f585e30be237a412c89fc9c6f0ee41e58ddf050e244c0288057000e38dc70d8e4b1c9a37dc23a93f69c9b384414b8e789c971b9c2fa83b90bd6178c34293df0f264a4439684e9252e1f449f24e379226015c71b83c107960ad41dc8ddf050e014400385f50bc637dc2628e4b1836096472a84751cc1392e2fa85eb27be13b271bc3cb0772377c143891300a2001c2fa81bb0bd606f4276801b007217d42f184c51bca4f7c23a8dee9c4311444898051194216746fb846908be3b1a6ffc0a714c937de0dd81bd1bed167600386e707720f2c6ef828700a2178c342859d27be1e4c948872d007247143e886d49bef00e400d4df584b239526efc99500a1244e02881bb037a244c48cc0370035244e4898e731bd6014402b83cb07720f04143800104b204a415a8e0b052e306a489c9191db237ac02b8ca71c16041c4894ca787960f040de81b90202139415b49199ce637ac0288057000e17d41e583b90bd606f40dc845100ba1abc48c8103020e382c08084e70ec61d5c14986e721420a1c000822b12ba4864991855b249a3be475f866f0d021b5401c91c50e5a1fa478249199232114402885f50bd604a42744a778ed20b6c12c8001132b00dc9f849199ce601440de81b91226040414990a10d5e01746f5805100ae06ec0de80010456006c4ae80392432156c75f49139ce637ac0288057079606ec1dc83c1037a0ad47058297003600dc143800104b229da0c9c1bb037a37dc9148dfe815f117c6d940a981ea0522028c0af00a217d42f584e7000e02a402880af0326195634280aa84131a1437387930d62) (q (ReplayFast.packedGroup 6 0xe46e384851e1e12743558efc800f2464003491f8d26330a48cc49d1dfa04f40998f19093a3bf44898ecb27e200cc23e8dc6922700fc25b92ba91eb0f2c1dc81b7037a0334068803d0511001e003827f893a051c77e4133893a3bf4099827f0d42371a13fc49d1dfa04cc9098ecb11ea09fc73e849d1dfa484c76583cb03760ee41e083c7037a135c26a86b51c2a3c9c15f829d08f6006c787803d00764c147318e311e560d1c1948c2e91eb127477e813324263b2c1e583b90782178c1e385f10d6e08f447a91fd0f321e9401e803b0db2398c718868714fe3caa47ac49d1dfa04cc9098ecb04ff11947724193836e06f4065850d01a504ce0998ee5093a3bf40c98dc70d6a48fc00387a50bea178c97986dd09963b2c0a3849d1dfa14742dc847b1e1d064e8d980068267001c228827f1cfa017424e8efd0f4a37cc4898133010a371c0c9846f08ca3c3c7658a0b0e121a2447a4913893a3bf40038e15122646cc6e3491380ba001c6f9849d1dfa06ec0de819308de11940828f0f1d96282c38492290d121aba13fc5f50bd609fc99a84f091eb06f40dd92291cc638c475b832307720f1c19f849d1dfa06e43578103020a3854080865123f2311c62288c191a63132384c7a525d91abe73183b9078e3adc19f8079120e241490c89d709724ac47958f2f10e61ee42a988008d4304e4904449d8bea17ac279870909d2230424e8df30d5e13cc1e583b90d420a2409a87028d431a8424e8df3007e2304477c065026e01f2460cdc70e123854025810d0d5e398c011849d1be61a8401f848309023c64787868918a21134718855325263caa3ccc1bb037a01c400d46a18d5e3b2c27985e30bea130c24e8df30f321a841e583b9036e06f401981370512034a3ccc4f30bc617d42618ecb093a37cc95d80330d411c263578e63093a37cc27985f50bc606f40dc87091d3a04943818253118201ac3cc81011d96130c14982ad055200c434192bb1e4e39f401986a91b8e013c6fe820c91833b9427987091d3a12746f9812510ce017c2358dc690cf17d42f581bd0372040415684e68f3312746f9803f037606f4035801a8e131abc24e8df309e60f2c1dc82c10512048c381c5f5036e178c0de80d1019600fc26146af893a37cc01e86af0e06371c235848308ee12047728f191d963c3c505932d0d160ee41e392e90686087a381c6af093a37cc01e80651dca11a422f8f191d9648ac51080c101091abe24e8df30cfb00f49f8449d893a371c33e84831e3119f63578ecb0d1212746e384f30bea178c04c84c90bd60f1c2f8846b090219f4225925d1dca3c3c4d5800f0d6a493c2a989d48d5f1274350c4771b8d127624e8e150132017c4338006893b13cc2fa85e3013213243508dc70bd6035c27486af1d961274032800709da06ec1dc83c70be206f400d8035006e38c473184751e32267c3438f2b068e159c19485391a051abe0328df68d43035c27985f5013217ac35086af00a201c427446af8d42035c27985f50bd613b406b84f30bea17ac15582e109d11a8673e804b0212022404c818f1e4e19f627985f50bc61324235848308ee12047728f191d963c3c344844b24ba003c003890d0f3616dc9f2418f853a1aa44e540e38e7e275c11380e3031e23ba2adc62f03b114de29b8aa3156a234455b45378a6e2aac4748ac08a6f235c4678aa6891319f474c434988fa121476142e180e2494a16ec42905b725ac4cd42d785ae0b6c08281091b750b6e6ca810d1bd50b5e6cc8dd70226382a12ec1b7037207da11ac06509d1009e02b8a32801b36ac1dc83cb001a0a346e38d9504ba2bea006cdab001a009c3bd8dca801b01446ca8dab001e122400641af8f3e139a006c051001a36640348da71b56015c024814f1b96009e32a8026829f0a641a4836e804f01440068d9900d636dc6e1802708d236ea013c051001a36640348da71b56015c6ca802705321c0a013cd991b56370c0348da7009201ac6db86af0456257c4bd81af1b8e003c24482db0eee1e3c6e584d91b7500366ca8dab00ae01440248089029e36dc0388da7001a412c6e1400d9b5601440a78db700e201bc1e080d707960ad46d38297004e36846ca80890092003c1dc823509121a1460d8287001a087a013cda11b4e0f041e38daf06fa0d4c618400d86364ba440883391b7e36746e78537029a009c00642359b5601440a78db700e2369c14b83c101ae0f2c15a8d9507720a346e3825d183506be12e878305b5053e6d5805105c201b46d082351b7e36540448d9300ae01241e581af077206dc0dc82d7050e369412c802905ba13cc3288709184a29945d58bdf1b6618a430086490ab627344a7850d11de30840a784990bb10b5e22880d70bea17ac27482e11b560b5c14d8dcb052608ec3508dc3046a36fc2288709199d1a86028806d001e0f2c1dc922b0d420a32384cd951b56014400783cb077206dc1e389ed26524cb41468dc71b3a373c12e91b911ea3692244c2530f3111560db81b903f10b76228848885af114406b85f50bd613a411a8dbf0ca2114406b85f5036e17ac0dc81fb084a13c4028804900ae365404480e5123e25f417082351b7e36ac00783cb07720b7416b89ed177e370c455828704110b5e02b8dab1b2a371c12e82d685bb1da43ca82dd04ba371a170c4511b2a022406b8dab00ae) (ReplayFast.packedGroup 6 0x4ce09e86aa815704cc01380ab000e00343648cce826708d43d98132815702ac0138dc30f6602ac0138dc30bea17ac0cb8235a77201420d7c00f006601420cbc05f09d1053609e800c815f244c74940ab800e1a1405786f7015e001c34291ad004e17d42f58197035e003c024814d0155034e09c82348157009c00381b7037a00346e58da70d920dbc6d980ab12ba12ec90c80d304a60a146d2822d80621a0c10641af804e001c02886c927e200cc16c80aa832f17d42f58dab032e05962fa85eb029b017c27840af800e1e4c2fa85eb035d02ae6db80af1b75012e0db81bd01961c840664027800e009c34280ab000e012c0a681651bf227b46654165829a32840a681b7037232f470c414d8096009c00385f5079617ac1e08799029a014403582b502ca13b40138077000d088e0358ca6829b012c3cc822300d60532111c00700961e6401383cb07820ad40b285f50bd613b4003804b12b1059635a86850dce1e4c3b3866d0daa17ac1e0927a8097009c003800f00a200fc01d804b1d16119423b847b1d1e3a4c2ce8e970d6a0594116404b8096003c028803f044637e21a4c5eb07824832111c04b000e088c01342d9801e0b640284223801e014401f822305b31e7c25d8e40832f065c27842238446119423b8ed884473aec2358ebe832f0f2c1e082b700a206f40dc8ca1024e0402025c00f00a2009c00385f50bd61ad4025822300ee27ec276814d8246329a017c683005d039e51c8169145d01de35a8e648097009c0078051007a00ec01f804b00ee009c00786b500a200f401d803f003a001c3428e6508ee2a2471580010dc24ba43418e431d5a0b644a8802e80ef11ec23b923f000e1a14081810b01ce01dc71540e78d6a1a143cf84d709761b5428e85b91c1d01de03b8477247e15ac5448001249e1b843418f091c8605349748ead005e0d5c4a793b5032d012e0078051007e39ac0258117021624bc75f404b801e014401e803f1caa00ec7138027247e1ad400e80070d0a0f2c1e0804b151225e43cf84d723fa3a9436a8e0503120c8c42380e706964d02025c6b50dc238fc0269293260a3b4a013c075000e0f2c0db83c1004e1b2448c890908e2120c23e8cbf0692122475d897b001e007401d803d185a389c72a8ecf09ae0aec33b87771c0a012c085829b149e01e42d98907120a39ac90c93b50d8626840c4820f09c615ac1a58163032e38fa4bdc007036e06f43cc823501a639ac0938253050a1a8c7028e551326008c8e392589213009c00386c912323b1c23b8ef91212256609e8234921311ec78584771df21194770802507960f04007803b121237647178f1d09ae384415d804b00f216cc4828e79276a1b0c4d0818909c615ac1a5939f1c89242608b810b12123be2497c4d71c091a9e34780828b3b135474944898976130475f4027804e001c244859d0d4e3b82427c5eb0782215a353c4831db211f425a8eba8b3b11c4028800f0b3a001a244c027000e4aa4028800f09121a9c238859d8b3a11ac77c46a79dc237a4241847d090a3b6475d8a871c511676238846513da3b1a013c05100ea01ac2ce8149004d167602880710d4e0f0403583cb056a003c00384d513da167473c847d1cd516762ce8f1d08fa3b3a2ced2a9109e0a7460d89190b3a11f46ef49199d3211f4745484f9c2211f470246a7909e3a64353800708fa3a2c25ac4b5243d213e028806b00e2213c7268e1b09061354489ce73052e382a427c3c100a201ac1e58071056a2bf2384c39d0351148601e85208d5f011400f467b90fa1b72290c691050a087224ec13500a108d625d92ba82570484095805083270504180413380be4212071c5f50bd6017c11a401f84fa4d22003c49d1dfa001c00780e31d9604cc70a806b00be019c7728dc71c9211c42378f191e1e484c3448a0b265a37cc2268e311e56064c00f8531029a398c13fc681065224ba099c5211cfa038c76580070092003c24e8efd07960ee41e083c701ae04cc724806100de371c772847108de3c6478792130d12282c9968df31c623cac00f81050326398c14783470d5e0ca43848e9d056a0a5c7408c948327282c344921307960ee41e391b9043e0a3438483428267127477e813301c63b2c24e8efd0326040c08289131be5064e290818d000e035c03a80731cfa127477e83cb078209fc0c98a6709aa0afa0c9c49d1dfa0a740c9427f84fe035c2908e7d01c63b2c003800f093a3bf41e583b907823a7415a829714ce04f414691b91d02306a290c0e31d96001c007849d1dfa0ee41e3806900e2018c70a8ee51b8e11c42378f191e1e484c34486b714164cb46f9844b1c623cac08292e70db23adc1a18519064e29a20c9c4d51e4d04ce9368dc681c7001c007849d1dfa0f041e381331b8e11f4232802508f63c647728f0f0d6a1e640378e7d1c921484731868301c61e9438487411d6e0df479583530a76211c42786d51e5e19944ac40e3800e003c3cc8e7d1cc601bc724806b1c2a01241e583b91d3a0a240858297032637cc044924d01c6253a0c9c007001e12740c98efc8a43001c0378e49001e1e6473e806b1c2a1ad4024849d1dfa1a2c2908e9d0cf64ba475b467b852e0d4c95180e68a431a2c8e54133800e019433d4007893a3bf40998f19000e3b2c23e84790a42371a003c1bd0376006c00381331e32)))) (q (q (ReplayFast.packedGroup 6 0x383e31c841d106e380234fc06d0d3d382e0648e098c3e22a26f7c9d30b2d36061868dc70ae622746f74a8b95163602702c3c5068d38063a988c29bfb4de44b5894a9bf71ce49a14df9848e0fcc38f82e70a960ce41444df78eae47fa6fac3f31bb5370e4b684f91b8537ce38f856e9403142c5004d7f91a223546bf4def861a15cc20c889f103d37b638692c69b0b23446c24deb904a4b7437a4de98fd625626f2c72105150b6e48382db26f1378638f92d69b07239c6c14d819b0a239c6c04ddf900e22ea6eec63f2741376e38e88ae9bb31c841444dd789f210dc252499b924e266c2144dd38c821d5c07f93a08d830b9c12384210eaa04cc24786c10dbd373e2ed9202994f1d946534dcb913e092c1e84dc787de084c3f7834083a706cc8df896f03a626326e1c437131212926dfc639274130b63178c2c9b6f209499e4c95819232526d9c2130fde0d12480c901129536be08d890312d90a4607d82909b570c0c4c64da7881607626d2cda51a9115c607e8570861f06ec18791ce9b4b23646a5426b8eca03520bcc17904d5368606e840b14d936769bc8d9992d624fa6cad0ff001e210a6c9c3ef0e36084c1474ce3883a334e31f87532419333e036823c853f091414f89fc999725bc49c417382e605e400d4cc587e24b0a661c3c5076e0d02660c3110f8932fe1a083430082087265ec3110fbe4982653c4211512091c07f87b306f60afa42ec82310b9328624886f086b30c3c00d429fa5fa24e20e9c29f06b2074a64dd1bf03b1325630f81ce94df20d4537448f856e30d415d448d891a123c1284c598bc617d438184c898a342641e84c45807a48aa61ac069047d30be18883d0985b03740ec4c258322074a610c6650cc221024fdc9fb068d2a8e1f78aa29837084c1454c0ba38210a25f8c03f089d2fbe00c81aa977f471c1074bbd8f7e19b25d5c63f10c12e9602f812a956f091c1f7800d23a60a1a55ad1c704152a8e1448a8d865e0f42545c8dd11c235fa544c6430846230a53fc17d039d29de3b0866c94df20bc33649d58e022752536c62d03b129a61fa80c9051929963ad92c6949f23746c34a278322288631681d6943317b42614a0987de05f406481ce9403026445449fd8c1a4e7240fc66d103e08cc1bf49fb878a0a3a40fc81f105219b24eac0a304cd272e13384a7131225b24d6c74913531d3c33649a58c7213b24d0c3ef05ce084c12382888e971d2c3a8866c8f3b102c3ce45eb805a4a4a2e5c6330bd5125e2e58496920b1a4c48246f789161bda2d9c6250b65012e340804a933f0b24546499585e642b24c9c06727f909060278240836b015499d4151836a05424bec3e11275244631989108d0718cc341456f87e615ba244c3e509110d5e31f8356869b18441a646a180ca1a8225fc05d097d25ee35a92f292f30f8c97247b38c821eca057c693015d25de1f6936e92b318849c4495180e22682110c0450441218e20b927110c6215a49dc60b27b124be305893b27b105ee0bd81ce9233207c41493d6922718d485149118916142427649098c221454329490787aa0b3c2144905888e187c9d1414d8c1605323d9c41f01fe07823ccc6bf0b12117237bca0909891aae3aa80d48d4f06845a446838c221424329458ba4de075a08ec1d90b1604722f5c50f09da177c32945b38b4647522cec6430846215a2b7c7eb0b8514d63a980d4897b0adc15d808b222d12761f790290681122630681c686af1d7c4108860869b122c28484c885b313fc08d42358a1e194a0a1c14309d9082602189d9238906be39488ae832f1d64336418f8c8a07fa0b2c50b1151053605081c6828743fc03584e6826710843aa91e0825b20849bd412b88462802071c3fd0586091421483b101a70d3414f40b9895e12f42fb40af808641fa055c6170916489a03bc6b310ee1b6a025c329041d009e0378c34801b012c01380ab1b7e01dc6dd80b9001a001c9ca80ae817302ac01380771b76012c6df847f1b8501de01380ab009636fc00380771b6e244401380ab000e012c6df80771b6e003490980b880ef00343538db308f201dc6e140b988c236ca057c4731b6502ae05580af00be04aa057c0ab0096127403280af086a050c05c40af800e012c055849d00ca17d42f580af1d8604b427440af81561274031806100ca040c0a185eb0be2012c2cb83c107960ad400380b90d92034c76c80af1c8615bc61b40d38092001c233847f1c1237a47378ee1011219540c78ee8817302e476e8ed908e63aea05cc0b91d86119c75f40b988c2117c77a40ab8096001c1e583c10156014402b806500c6017c15a80b9146e038c0698e9881c7012c055805100ae0f0403183cb00be0ad451b80b900ca001c72680d38a6a04b4057846908fe3b7205cc0ab00a2001c32a806502c902ae0d7807d035e001c06980e28097012c05580650469012e013800d000e012c2908da48097009c025800d0246009c00380ab009604cc6e1814d1b5600342fa85eb1b3202e410484ec81731b846d08053000e1b246d980310d06094c05c820d0f32253c6d389d706de19546e54133804e012c00680070d9204f465f404b804e003400386c90156012c6e18133197d012e00686850d6a065c02586d8832f1a14006800f007600f49278dd31b4a36743708da107720f1c9748daf12ee0cfc1ab8323167d) (q (ReplayFast.packedGroup 6 0x1bd24efc1590f820c621d7c30506c3101c1b0431f87ba181c4ef41c983620ebc18f81c8992b0fd464a417b8c360fd4061817a903f102440f411d81ba0472616c40d18594c2e31e9318a5134a2499885c2a5ff4f2c01a8017030d4bf61f69229882248a2979c30522894bb61f687d0a5d70d7c0eb52e783421eca039c19f08b201ca972c5290bed4b8e40e85290b294b0e40e882724454aee30d9226a56310dc88d52958d7e4a52954c24507b623da534c72114d1229e1ef88a6a54b14744d251dfa3be1b9c90e52a3905616dc4444c9987ee326294ec38b18154a4e1fb83d0a38f1fb48e3514587ba45148da528da6a23682745ce8b23dd493e1c58428a3c7161c9274e8b8e263a2a515c405145547061ee91b523c64702943c7c30a560c6293dc71f215a170a2acc5db0ab10c5e44e831707a149ce00c8013019949be1e3890e85b30b3416c4dfb859a37ea40fc62b103d066637987c7114d06560cc8009032949863d884d90f51496649491b4a4a71c842eb41af87ee06ba4f3c9e70e09493e26c9076a48b1054915c3a7086548a61cf84328fa318643e8514582d2451290ec6610ecd485638e8590a3ff04b471fc61d23fd058e15589511c7d05460b18150a4070fb437a51ff8e461f9c2c8509f8c3a22bc37a87110e46427a6fdc40b1bf547de35a866c9d87187438e81649b6f187438e848b1d85260628f853c92571fa42c8431f86460c7c4958260875f0f6c1d7493ba5d6366449d42b1883a36da048c2b10121095649c893d131a260412a43af927224fc4c6896b075e0c74130416782c6059c47d423184620ad28ecc3730569475614491d3807a473e345821e862b0c548e6c7dd121d472e345828aa38f10fc34c51c182d24d9a731c7571cc546e63cd80d4a36b0f7430381690389289e2038a26a35b091c35ec41f0d79260e02291f686c3064431683611306075a19dc2eb0675467e04c84c6a28b478c19651178fda19b2725c60d07ca392c24450ad851a0a2401e9244a03b00f401d833e8fb34d444be47d5904e115c36246578fb2195c3ea4a779fea3e3c082901c84c70f54131475b8eb629da851c3d504cd41fe37484f0a0970fcc772854aa0534a0477a501b868601041a04fd183963c127a7c62f081e075a7a6c3f30fee18642a5455b881e156a742ce85057d3cfe3ab93a09e6f37444518dc89e67190c07f87b30eca0014797c3851c7d3cae3458687068937be31c8dee9e4f03fc3ab82b89e434d4c15c466b8cd6199c4204f1d8922489a78cc3f114fe05f47824ef5867e3bd410e4f118d221cb240fc80f11711f7e18687ef0fbe207a40cc89f103139163ae87630cd93696333872c9b0b198424746bd81fe1ecc35e806d056935361f3833a985f227461746bd85760ad435e823e95170fcc92b46ef951636946a6409181221bba527ca4f1b09164e0958593072539067208e45020a04347f44f018c423c0496b4e298c3a22bc3888e8a82f3187c1f881789b13122c3a984ec9b0b36246c28d4c949f293c4658e289e1f148c4dbc6c90acd15d64db85749e1714ac2fb4f0989da0e4c24891449ddb1fc430d8eec9e0b3bd4943833e9e0303543738e8a9dfb10749934ef5867e1a541a14d4f8c7e1d4c245850b0285293e5278d4e9d43122c28584ed0e923a82778cee9185937ee06e8dfa9ddb05f47634dfb9bf630b2774c94d07613b961a08691197d123624683d09dc31cdc9a145d78a161ec213cc26704f225b42eb8989094d3b762ef85db1db31afc2734ed3886610540fc4ecf85f610ca765cd9904cd3b1e2db91c29d8722a42618d83807e4b3a6a4cd831a913aee87f800f259d3ade30b84c29c4f1fbc3ef89ac8c4719049d042a3881646fc4b781d90546188c71349739ce64cca2bbc80d0a3e169c0c885769297366413040d3928e252c47b897301a5392e4a18e4a9d53105c2194119813e0462752c41719a53a8e34686870f4d3a8628584ed0e9e19b49eb869309853a7e3a691e09bdb1d1c6f64e9d848a114a1a7c34f13193a660898f4e9b0f24e420691bf1859360e6c38d7f1b05361e6bf8d8691871ac44614e97901a3a3e28f858b8c5a162a739c7591ce53a168f684f09a971fac4ac820093cf27c44f34d499a92352a031c05f00c60ad26a4ce851a913a2e2ce919f01a93a1e14281ce9d0b23346a7433b882610ca197c89907de2a8c14485e30672152a0b6c89907de18844ac92d706760cc40b681ce84eb0fbc19782749d03113c990803f050d39f620982e3086538461f782111c2139e63f5895903f139de31f920d10ae1d645374e738ebe4eca737c3ef0fea1c942e14e6b8e3e1ea20e1c0a1038539a61f2814c9ccb0f948e64e638a161eb2730c529103a1f7c6604e5fa44632843364e5588c63e9a727c4e50b352e96186837c80c301845d24e4d886e4552725ca23114d09d613a83d09c930a4483b4e459e9a3f4408990189c87176c2ef84f09c630fbc7184e419e9a3cfc0848f829c7f122c27848c38d66230a71dd28521fe0a3271bc63909cd282630d8a089c63084c34383409c5b372c336407b80be01ec0088100823312248da81189c5718fc1ab8197241938a64628d4a9c4f1cdc9064e2180ce4a1270ec063047d386e7f58f85020a406a70cc8250b39385617382471bed268638d89a09bef107c6fb4e1181860a1a53fc61b14fd) (ReplayFast.packedGroup 6 0x3e32372d0a50eda429a269cf6908c23daa21ec2e9086510ee2f685df0abd10e6307855f06a31794329434f8a0613d455643238c2e157a09fc91712a100be34486850da61a2c43c887110ee404409f8683202231b443b887110f21a2c36986850d12404409f866f190610f463a887710e21a1434490110da621e4345813f0872517421d8495084a19bc403884711923234412882318aa31ec01787cf1146429489d8257a8b6083a017c51f0c4a17fc44886850d1619bc8d18f15215244fc452802f12a627c4191853f137217641a786e504ae1c12191c16106463cac623434f938216cc1a8834e805f147c017820f045a14fc1828257137227044c683510b6510f6641843928ba125429886170abe17b475b88c9191a134c8d190a9006210f44d388fd045a094c12d94552215134e45190a5227600c425c91e7087910e62d685a918ea134c63d413fa64e31b4641813f0b5231ec41188c9191904fe6368c6b28ba10e464184f51192323420b94610e02228c2508c272322402c1f4851d027e10caa30c425108e468c852913b09720c94a2dc955245a0e62636c8df161531ae63688df18d54c9e58281f528b64c9ca2ed1671146458a993c085161a1bec27b91591f42231c2378b13264e453aa2dc1f528a6517423d846108e6516c37d8b0ca8b702147d6945b1f6d5176a2e8b0ca8bf3efc4518fc0a8bb0214a2986fb09ee3efc8c7846522fe516e993930ca8b34abc32b501190e21a148085457a3d61922808d4531621134e30b9010899f0edc1d984cf09ae134c74282bf10562542a2ad1f90a1a0beaa29c3ed0b85514630a81cea387183c2da91c29ccb3994a27d35103ad4d4e38e892aa3ff122c32181b911324d4c06a859d0e461c443af8bbc94bb24ac2ce871123fd295e1f68dda94ab180452a8a5d14ae296ca27871d11ca2962a27ca5d0c02513c52983ed115e2952a27c60114ae23a452d4a578c0217ec52b8a5d14aa4bb4529934911ae297aa26c42123c1512e38892c6a8931c8c3f9854aa88f16e40fc544587ba0712a19c0692495439ea1983929d0f439c23e847121c108fe10c821b001e198411f4275836e09d42f08e868aef18b42bb4e6b85e239aa0e1c60b038535fe46b8d7ea6470fdc9914c25880e3092532c24f14c9012e016804aa8870f2c00686f307720a324bac0230001038e4ba80e2a71718e49c5492f87c224ba9a7c06f269d51062d68b6499a31024668431783760c5a66cc40307fe0ff466c543f8b5a2c1aa1ecf9d08ea3ef22d8d19122ce11dc7e042df8b620b7aa1dc341099a0cfa0e3c3e1038d50e6313862917d55076344941ca86f189c3148a62a86b01b49664f4592a20e4a6d3c0dd1b4d043e720810b020e043c7a2542d8c72165a79ec117022a3cf2065c015001e032a812c6c30cd93f5e81290f89eaf16c45ce4e1b9c3650b47ab81111fad50ce4d2845c97e313045f8437b86f61652879c5fd0bf631a2873d0e708ca43ca9dac7ef276927ee4fd8448a76b084c34c4e5f8cda092c72f4e8787de0cdc7435025a76a4092a0dd4191f3a506c7de47e58fca0d02a18cf871efe118c7c0542f8cc21172a16c10702163d1aa15c3f30a9550a61de83b306814ebe9d784f0a84f006400980cea84b055c0c154238c42152aa10c5e90be6139a52ec5ff0c02297253fc3f114fd295630085fd14a9507e23e9154936318044d8541d807e1132a0cd41922c211948be541b88c63ea2a0cc47108fa452a696c5fd0bf634b2a0bc6f30019498e90f844724c61a4c1a247fb997e19a43fd54158d0e1a2c1a054138bfe17ec69e541196ca168c5b3540f970a168c5c6540d8c0217f42fd8bd693f701144fd540b9e823df408a8f8ea8130fcc9d9854aa80f1874261540583063bd2409c8130b29500e1f083e5164d500605d801a893f198424f4bd98bfe18042fe8bd89567004400781008aa3154455953ffa2e646342388fb2a08f0fbc82353fd8d1e111a5f8c68f17e14fee03290a0a7f325140eb53ef86a614ea546d3ef0b5616bc5bf433386662a3272ec89b061a39729fbcb01161e0e3c58153f58b622c3a9f9c7b90d261fea4fdc3ef007e010c4fd53ef9716168c5c153ed88ba19a42974e058d161a1c124828b051200ec70253e78b121d129f2c06700d22e92619ca6718654f762ff85fd1a690d661ac83d0a76b042c0878fb2986730cc9da8c1e94cf4e1c53353d98cd219843fd4e0b8e42142c70553b5858a29aa05ec0bd03fd4e8e5b285af16d94e7e2d885a917154e561648afc94cf47445335389948e0e3c51d538785920b3c58a4bef802a2fba935d26b0c7e0fdc9918357025a19b442b8c990fb60ef49bdc5dd0f8949ae389926aa6df46d49b5d351144d445e3ee9116a6cf122c060850d24814d4e30c863f24d616448f7927907661d7c906492b8c3224aa9a4c3570c7e4d24388926aa693427c8ff83b310ad24ee05386fd127509560d8816904aa46d2780c1b91e0207829a1c68d0e5d4d0630c92790de94bae2868a0c94531f348a249718e7218bc0d983050812224c16392a9048a28a44a3897111724bac150533b860a4aa299cc62124d14cd620b933c8ffb1a543fe4f0186ea0f4219ac01906260cd24efc3f91e010dd61ba89dea65f18ec90653298032005c0804bbd977a17da993c63f09aa49c2991c72526431f9c2e1531d8766))) (q (ReplayFast.packedGroup 6 0x44d426a914084170d4c83c84b9219905063598025108e21dc43888790cde1a2c3428689005e26e403c8059130e486409c8a0310563874411838504561e14155413982721e143c38c6b097e134c87141398272118489690970972462209cd14f224243a4847916d08ce109c926832522b23fe4105813905a629aa02cc079004a1a24342868b10f221c402c83990282453c233926d22b105064238461225a425c8c4814121e90e6602c8079004a26e434486850d1621e44388877108e1e143c38c6b097e438c83d90ed11460c94269839912a9134e83d88bf25063f9a25fc46120fa096487b4059804a26e401786890d0a21e43598a031056208c70e8059070a08b4115849da242418412bc353217908ae3c2876d0f0e438c26a90ea80b31acc0128a0310563874411838500f226e401786890d0a1a2c43c887110ee211c2398059129e097c115822d0eda1e1c635835304ad08ae03c84730d660094501882b1c3a0e144dc86890d0a1a2c337887910e221dc4238107108e1dec11586a109aa403c92690aa84bf097c82e90730972413212fc78704be31aa02cc07908e61acc0128a03105638744118385137200bc34486850d1621e44388877108e0164155c76d0f0e31ac116825706a6097e82c904904b3228c6214257a1661354857422d989e235462d40598e7e01e423986b3004a280c4158e1d070a26e434486850d1621e44388877108e0164083cc6b2106445482b90b100624fba02cc6b3004a280c4158e1d070a26e4342868b10f221c4423877b04561a8426a84d7219641c4807902700b2022408392b28457000489a919d02830c949b24079804a26e401786850d1621e4438887700f2050411587850f22441a115c257045613543b68787221108ae3c390f882830504012407980f221dc34289b9004a45fc3c389f521e101e6423887710e221e4337868b0d0a1a2401789b9004a1b4c03c845f045a254c4f88955255a09640a0c1410455096622f825704be127412c82aa893b1e1c635425f8f0e442a12cc45f064a1e1c87c88a30cae1f4c21b865d0e0e097c9418fea84af429489d91a3231e441c1928427187e127460f808504b204e4804422d90ee21c443c866f0d161b4c3428689005e26e4012807904ae08b4852913b234612e601884b8845b08b4155c787210108b6018822d04b631ac25c910a84af0094342868b10ee08ac0a281370002463c45f8ffe845702140124079a23a42348b191670eda1e1c3c2832522ca43948aa84d5028a452c17f830104ae094c55a4025937200bc34486850da61a2c331887910e21acc43b807904560094a2e8f9d211a458c8b3876d0f0e1e14011916521ca455425c84d5129e452c4eb82570ece0bfc17c926b0a2231944758c8484af0a4c15584bf2175009643b88790d0a1a244dc807904561a2c3378871108e095c01285b10f0a3ecc000897511460c9423284b922e6253c4aa838513ae4ab483187d30cb614ec924834b23da430212bd0a51f7e468c011846522fe0e14835853b06960d4c8f690c6804b21dc43c86850d1226e403c822b005e1a2c3378871108e0094a2f8fc11ede0c940188787041e3e144a9895513e24ab432b87d3086e1974383825304be4bdc7a3402590ee21e43428689137201e4115802f0d1619bc438884708ca009412b90952302309c3c38325097243c44a9895513e24ab432b87d3086e1974383825304be4bdc7fd4257804a211c1c284d50dca1db483691a70a760d2c1a991ed219108ae89d911d1f221db43c28465227a44c426a912880f326e401786890d0a1b4c345866f10f221c443b884704ae317403c822b08e6118462684d318862292626cfb91f5e1db426a8fce988700c4299832528b212e2115c87110f219bc34586d30d1200bc4dc88770d0a095c4238c5d00f23e2c7b48fa30f0e1e141928f7f1f3608ac4aa922d07334ab432b85a50732310c46a8823189a15bc6494c43988615bc63f422b917e082c7a1825325ed01e6240846f08f608ac630807922361db488c84d5224531868a9915d0eda13548b8422b800242243b684d5212101e64238023064a083c29d894f12aa255c1a589d7255a4c243e9865b00f245243b6878722a243840a382ff05260aac85b804f045501e61c291ed18c24924027807904561e1c081829305fe4142630d0b90eda135485f4c5d98ba11bc23d914f2242423c8b683850046418429d834b06a647b485e4c5d9f2a3f2c7b88fa10a660c94018865711fb4abc1074257908e317412b8f951f42231c470846118ce3eb44128385189e47b47b383531ef5095e23d89a7211e45b4470802311fa095a62ec6fb11be238462e868318c1309e8bf88a3230123be451876d2272451c26a912e80ff26e401786890d0a1b4c43c887110ee01fc1808145026e23bc2638d3480ff26e401786890d0a21e443b8c271a6a46cc91b84c7155200cc282807f223644c42309126984f26e401786890d0a21e44388877236623be27b8c27226a446c8988d3d08c212842b291271fea00d44774c6ba1a2435c86d8c6b0eda118486e84d521a531ae86d878521a9309e27b92b0899f091c342868b0d421354267828e955b44e4299911a91fb23f419288a3211d26e63698b0c934f449447ec8a3224122967c78f95114a1db426a8f9689a70004269876d09aa3dca452cf8b08c2) (q (ReplayFast.packedGroup 6 0xd5462b4037805603946e28db524a2260c90f84ad006e19c433986cb0d9a37246e887210fe2322201bc02b1b6a1a5c3728da904561aec6e685e90bc2227c2f983cf252a375434d8983063601140728dc5009a36f425a80371b9227cc4f886e3245a24dc3da8dd124ce36c442c835507290136256853104561a6c4c1831b08fe1dd46e085531ba2212c3da87d7256e2794367403784561aec6e6921f092a4944129869701ca37141e683bb096a020c1468dc909724e92015c89f113a00ac336845b113a227c015866d0d761a6c2f485e10be60f3c94a86e5009a11d423e8675079a0f0c44d80371b7a36a46ea8dcd08ae135c15f8d9b053a01540298dad0eee153461b8c3d13ae20245094053897212749ad8dc8806f0f341e485ef006e4fec10e930727b6057c00d80b1247100ae026847508f211f401592fb1b7900ae34a86910cea0f0c1e484d700560124037807100ca368c6d48dc11b9237446cd86a309aa3734371829d00a63754350837d0731014e3da835f0cbe1dfc117402b8cc2135c34a86910cea10d42f983bb0bc217bc22e84d5005600dc020803d042e37046e48dd11b3637346cf8567039e365c26584e30b061a743718539094202246d18dd517ae340c02987b502ce197a015c66108ba135426b86950d2219d421a80811b8237246e88d9b1b9a138c2c1876b0d3a1b8c6d18dd500a6212c3da81050056198426b869108ba020427183c30bd2078434a814b0a1e0eec2f083c90bde07fc0fc81cb02be159c00d85c5016a08641d08f0482972264328851d0296511c79b8d8a82970f242f781cb016e422a082cd9b00a61b8c09e802b9b360f342f98d97012e00ac044801b02962502026c0e5009a4bec6e240e58d16163a026c47b08ee10d477d8f0d0b62196c791867f020a013472386a11e4a47b473d835f079a0f0c26a84d71e3e0afc3e98e12809b1a841e683c307920e1c17087b323fa135c26a804d020615b2026cf1f0dca1a4478d86e30d423c943528e1305c20a4c723804d0cb63c8c3da893725ea03940448df1027a15b6328843103fd04163508f250cb63c8c3da867f086a01bc27185850ada243434d84d71cf63c7c709804f053a1cfc1a5822f12ba257c9ba92f50dc63c6c2908df1020a213239fc5e10bde48bc2b389628b6301d41e683c307923ad439f85b100de138c2c28f25121a1b0c9a784d71e3e39ec15f8e1306aa1f4e14e8c308e7f3ad41e183c91c8e1cfc73d837d24b50e6644e889b0d7e0e6239fd1ed27d62542383c4d71c0d1b9644f889d20491a8644e889b10f6198a32bc89d1132195a331c6bf0b0620ea1b7ce950a9a0dbc7818edb09ca3832159c045079a0eec159465d8ce219cc79684b51e0d196e44e8899067222043fe465786721ff2323c4b51e510ace15989ed0519053e3bd814e850b094c1158697009e3a6c35d8f1f0c8e37c414280831e363bec3b88117029d191e11586bb1e3e094c0278e9b079a0eec04c8111051a053c25a877d1df516c61c2820a84bf10cc12f458f913e22748fb449d8f46127229dc89f0be60f3c2f485e11dae4a5475e453390b24c3c9b644d390aa22f2267c4d71c2d12fe73a8e6d096a39fa24ec89f1132127225cc89f11321da43b58dc9093b09f478843998b0621121aec47108fa3af2155c6710ed61b3a147cf0d08e2370212fc3551132226c42a8d211a52232c69542599baa3bcc2328ed684af36a473884651cd908b61168dc11dbe1194762422d845a36d42378ebc845b118423d8db88457227c44e86970cd9082e7718ec908ca37120dac6750ce63b520c9c3a106750516299867f0fad05061e291d882730fcc3099256826f105c42b41078916489203fc1b50c8e24544af407984f6494202cc27b188900be083807f0272016403c8025137200bc34486850da621e44388785026e05141809323162223bc23089a6826f449c230911a820f04e402c802513721a2c3c2810710e21a2c3698689005e009402c813900fe26e403c87850282082c1928193027221c443c868b0d1226e4012807900b201fc3c281410416228c34293231896330c1f7828f026e0212105d1b322b905063c28461028246cc8bc41418f0a211c12c8107a366000203fc13900f200944dc802f0d121a2c43c88710d66211c1c28a03020e20ac4118e1d028211cc000807f045a09648338353218901fe03c887710f21a14344802f137204e41c28107004a280c41588230d6638740a084730b1e162402c82c110e2416c85a91391d5a3abc556876d045a228c89b835d09b617dc105807f25ae24ac9918e3f175e31a462f892f184501fe02c8025190e01fa105c4390c2631e20a0c141041608b41a987852235082e3c290b882831e1482f413980b201e401289b9005e1a2434288790d6604e48908141070a280c830882b1046387412b822c8283453c23391b322b104e602c8079004a1a142398461027246cc8bb4139804a26e4017868510f21acc1c28a031056208c70e822d020e44d4861835320c9041e02c8025005e1b4c0a282ff099e0c0202cc1410d660094423887710e221e4337868b0d0a1a2401789b900f201644c392190272280c4158e1d10460e14116849d005e26e4012884710ee21c443c866f0d161a14344807900b2261c90c8139140620ac411822d02821acc70e838508e6097c083877b0416) (ReplayFast.packedGroup 6 0x97e1fc81ce84b30e6c84e4257843a0d12116c3e70459090630e8a8a845f0c141c6880d06c108b6186839b068508ae186839b08220df210cc401125d085e30989fe836b0b8c8f2419388264a620bbd41908de121423d914c82e318ec2fb416788c211b47cf415f87ce3aa20a7c61d0de9052e23c8faa828b11f472a4131852e3dd2082c3e70325039649e89bd0a79026e1b3836280ff1984333872e80631a0401888fd028901e6743943080bb1b9c90e872a809b184c9014049904e1652022c6bb0cd901066398c6f118a31c201bc42718c500ae4648c64803f01043a1401d87760f0c1e4802b009a00dc345801d243e08b403b8259009201e400f805d0d6e095c0228dcd0136372403f8dd110fa19ec32d87a506fe097c6d8409b913e22643cf872a80ff22dc03f4045809a007490f8049006e00ac116807900ba1a2c00f807704b2227c44c84651da222dc0228ed501361cac766807f8eda01fa04dc7690f3e01fc7664045809a007490f8049006e00ac11680790d16007c03b825907760f0c33d865b0f4a10cc022407f9132226c42488a31b1e1b446c8407980f211ac2328ec080f336f422f8db480bb00dc3458053913a227c3364049806e1a2c44f889d00921adc3364049809a007490f802b006e1a2c116807704b236e475e84771db6007c77588b71136095c024849d0f4a3b9c3b68c8c80933bac1e683c311360adc9d38e90808b226c2328ed11d1a3a9c45b842718cd007e3588170803b00dc2f985e1003e12b4024801d093a0164265401d806e1a2c026802b003e12b411680770bd217bc02486510b7a167c2b585c510fa01e412c83cd078600740209337043a014c12986d911561ac412b82b7008a36e475585691ddd011602e8dcd1b5a1dec022405d80ba026a00ec037009a00ac00f84ad045a012432883bb078601e4219868b0b8a21f424a889f113a0f241a191cf0436474c00e8253192a014c336820111561a6c35881030262095c03f804f020a039203fcd971b5a01fc6cd409b88ca04146f381111d1901e644185c4809317cc2f08048803f17cc2f0809b003e012626285210985007e026802b013608b403c80370082473c1e48811067a3314345821d0776194400f80c104f63b4c100401f809a00ac04d822d0ca201e401b8041239e05dc345821d04a60f24408833d198a0f342f983bb0786178402984cb0db222ac00f86b104ae10cc10081030262025c00d804901ca04146e6814f1b5904162328ed1029e3a32072ceeb029e3a4204dc079006e204419e804d005608ac50586b3013612dc02988890db9026e0728db91db6120476f4079806e1a2c03c86dd0db61ac40298521188a09ec04d92130f5903960728dbd08ce3702072c46b08de3bda04dc03700f21b740298c4504f60eec1e6899523a62824290804d005617cc1e185e10bde08b42b384c306721944219820080a717cc2f0805324a213143cf84ca80f300dc026802b0bc217bc03c898313d608b203cc3bb0bc20f242f787f10ac6220c1a14053879a17cc1dd85e10e4213243d2828c806f014c026802b07760f241058dc51dc649444c1921f095a11bc2358a09051e3bec01b85530aaa0d0c3288147140d014e015804d0102487c03c8053013636e423686511b81026e23884850ca23b7a040c35d1b72118c6da405380a600ac026807907760f2404d8db908da118c6e080811b69026e015804d00a601e41dd83c908fa11c42428ebd1dbe02069288983095a00dc50485530aaa0804218834280f34a6c6de84711db5014e015804d253601e423884631b6a014c6de40798056013494d8db91db611f475e8053828e00da026d23500be17a401585f324da13a201bc2b324a100ae01592fb006d011614c8c38805700ac072889f0be60f3c2f485e1008a3b2434b8983243e1b9494a8e7b1e4a020435780791e36013433c80531e45020607286970dca39ec142925080f317cc2f086af00f21322026c04501ca00ac76485e90bc2227c2f983cf0d2e4a5479286e51cf612b490f8983009a014c0408f2280a70c6c19c805281030c6c2f787c710ca0cdc029c4d31d69013602280e500563b2434b822b0d763c7c25a8f1b0dc617a42f0889f0be60f3c94a8f25095a14c434d89830636154c79187b5009a1f5c4788a04809b212479240458056120c2428045009a014c25688510bd2178444f85f3079e1a5c94a8f170aa6216c79d4053908e227444d8ec500a6198c76b4053908e21644258ea70cae3b52026c89f0be60f3c2f485e1009a494434b89830456487c25682530dca4a5418d869b0d761254298805301023c0c7898f390c8e154c79a87b50fae4adc4f2931a810308ac34d84eb009e487c24a925104a627944f1809b13ae090404086e30ed61c12040c45101023bfc357836e810312d42674053897e3a0c371876b13ce0aaa026cec11d8a013476a80811cda47b44a8834b09aa15ac2c18ed11dae1a7402987b5102d020635184d51da2014c4f189d704821c1a029c6cf05561ddc766849d1d190136228889f113a1a5432d86e50cda14ec7538e6d09aa1a6c29987731da101160158451113e17cc1e783bb0bd20f0c2f083c90cde19c436686e5252a12fc0228ec11d8a06d429d8ecd0cb612741bf8ea708663a341aa8427189d01161e183c9130612b432e83390fe2154c1bf8eb11e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdee1e9898286db04bc1c94089814e36744be4029811200a215bc50d017e38220bfc6310b7224220a0c7531bb903e629185b72632245c2cb405b80b60bac176817f0b6e10ec0ff405b8eae088c31c80f901ea016a07cc5230b6e0ae407c91ed06f645ba07cc2b90b6e20ac20c9319057622b40a083b707960f3407c42238a4616dc31c8457009103e612791cd18a2445c369888a80b7148c2db86390ac220ac98c859508ae016c1b680f9113e445c951405b8b6e148c2b0882b0c72165426e841902fe1d5c15b8223079a016c2fb839f248d15863ab8639186e03e41e183cd056d03e62db80f90877183c11a40f981f203f421d817f03f110ee29185b70c7206dc30d843b02ea489c3a28561092216540249316986f148c2db91ed009230d2618c61b03f910ee30d81751d8d093646b8ac282ff1ecc0cd819f25ce03fc20f87570a4616dc31c837b1e4e0afc17583c5049a093c00d817f070a207441384f10cda445c222843a82ff148c2db86390b2a115c88b87c50cda1b4c222888b02fe0e8a1bdd1ed06f5309e17191ac98470fb484f4c1f8f5e1b9c3d8493b8c6224ea1bbc37706e60f42189c31326c12fc630c87e912561c5c38586f5110a0ed4368890f0cd92f5e2928106975f491c11a4b6985ce476a55ac61914e12ab61fc942294e31a1c34285908357004c00781aa942706ec05894428057235c01547df873a1f7a357c89d0d5d2046203881086cf05a41b3416788de059a0a2c475028905061de8140821f035c087420d85e60832477c60f11dd28261f48e7c8c8f1044323467d8c1e19f24cec61d2891082e1dd820a84ab0f8412a41c987c20722069c40501a5074e20281d281c72674071433583760cd2503c3f11fa11f7e20c87de940b18e478449fba7fa27ea154c9ad1cbd058e154816282db06dc0b649d587c62752501c39d1b010cce00e833293ff0b248e8407381f601ca4fcc3f71d1527d620e8e7693e714340559085037a06ec22c867b0036110494848038c76497c40187a4934b122c28689a493e318ec3d2885693db29cc4728a7093d723944678c8c93cf32244698c9093cb18ec4f1c3ed082e1f4e3e9927093730b841c149a7900e4cd2106c0c11bc902b644c9292805300a4056820c9347243440249878b463a3a4c1c401253a289a4c0c38b125d0f5e05083d692eb0b241eb479d8c521e724b1c3dd02990f5e3bf80dd120107161eb860b0389257e7278a8892bb22ec9bb8cd292ab4a344fe4953868e220419f49458a3e0d5249dc6530a3607da49bc2c3085120460c88810922b187490a48fd858624ba478c3ff125d23be31885b50ca50a7614e829b215d22fe43d859c8383027c0e0425f8c42097a12dd08721be096c8a148bd88a62782455c5472721229691093ae86c3203c1b042358c6608d2441c305238121de30785bb0ca521c64388877207e11dc81b487788ca11ac81c48719ebe3d7422f8f6090cb18d49b843af87160eba42dc70b10b648342ed85e723de0edc378485b87660efc8f785df0de121665379254909b20cc3a148179c82043c79e8f5502223f5215ac2bb13460ad2066c1671f31005600a800f019920462d38e969007093ca25473f88060ffc39f8d268fff143445447fd90421d84a2647d7886e180c2a247d38d9a215a3dac8070b151e96419882d0cd91dfe3148da68ef7027c76593a88ee7208c3ed81970e8514fe2d1851f0c9227e429f476d8c6a04da3b5c5630ffe157a3a1c63b10c11cfe8fc8cd48e0f188496b89590dbe4d0a382c3f30de91b9631a861310ae1b3490643558c0e05a41aa41978ebe065a371c8672109138637a85db025a215a180c28107da0c02045c08b0076138236fc3f719324c8c8f786cf8e2619b2366c6b924ee47ba365c8251225011637380448d5f0f2444c83bb003a0cfc40146a58c524fe432446a38c7e12443ac84ec8d43210472e883a8a9700fc5f8844f0d26152a225c63b10462182032c2ed057100e601c806508ba4a5c055844a8d3b155496242a780760a9a193c95b070208e2192c01d064a394c73383271c3d0c9671a83250652389234dd2a913311a5e00e83cd07760a1c364820a8cff198441d467d8a4616d42af42318832091c1868573061e06f4a21901d00364f9411840258dba1acc01286d88cf702cca00467996062c3c1c88afe8ceb2c1c68b8b0a8ce750445b446718cfa0142337c01325dd198e3318d3711d235ca331c8cf11ae34ca32ec0d71935196e31a88608caf107490645e188221782323c39b247913ae20b84ea8bd3104c17186de8bc30e6c98a45b18366224c2078ef08adb36ac1e8456981ea0ae2105c3cd0415159e23484831f31153629a81f68a7b125c2ec425987ce096229dc12f0246014229cc0d70ab5082e00e828881030204105453387c224ea280c01d079a0eec171828889d70fb421944d3920207620c9c2e303250e661f38398899f515c8da44bf861a3bd225cc407096f0644747434f8a020d3a25ac4711f3512864c289d085571084155449d88460af222dd1bf144d109e4a2864887330e84219415f8736057a08ec40b02390e5621b898086df1c7496b43678c0e1f348eb436387ee1c7c2e1435f87ee433a1aec3b319a50d568da89bf0a7d0cf605f8a7e867310dc81c43378c320ace38f935c85571d5415d428f882e0af2142c621027a) (ReplayFast.packedGroup 6 0x31166268c449e1b0c341c34f098e4e1c543364209898a08242644ef3810a011a6c9c3bf0426364c17f8286896b4e6c0a284b5229133462068cd0833f067c9e292b5012d02d605a8ef29e0b2d841c58b509e071e8c28e4ef7a63e3bdc3b3459b88ae209c2cd4ef78632372a634d30b18d21afc9a04323887e0c8a779c0c3278900d601a825e8f8b14a43e24ef18022061c12f4e4d9a6e19147264eef8a0e34126bdc0b51af53bae392880096d31c7c5b44ee3973a16bc5c34a5b8bf6296a76fd22305521b4c9da4edb919e2e6a6b0c24705ce0a1a52dc5fd1ac1296652c88e514b5026e04d82332446140276bcc091192301a726c51d1c9921763aa885c9dab2be44648af69da33b4455f88e515753b4646f88db15713b1e7638c1511ca3042763c8df11b6303a762cebd1582236c5614ebd9192233c55f4eb59d6a305c46d8c189d6b23244678c149d634ad41e84e4d8b5a3932757ceaf1586237c55e4eaf9192234c55d4ead9d5a2e6446f8b9e9d5b23244698b96849b3ab4471824c9d5b2aac4648aa8935326a473545c789a6171c7204eab92b24f4c43f87510f5d3a9e3a787ae9d373a6c5c54ea194de04ca74dc8cf171d3a5e00b800f030d05565c488d3171d006600c81552621360e6c18f6c9d2b05a47294e918fce1f6c43e89ad0f4d3a3680188b7200d3a2e17b87ae9d0f13e421b915f116e456a741c3f70fa139fe00b845c98a30fdc38f8c5106c539f6245928b1d41216e3a98cd311760d5c42d83b3103604b49db93209cf74c8c09644a18bfa16b421b86490942129273bc12d289938963ed89ac9af7030c00d4207840a081c4a0416382c60afa6bcc81b0eb535064728d4282b71efc0ad46cf8e4a1b3a640c9df03fd31f671288eb11ae35ea629cd4111d235e2405cc5318fa202c64043d789fa0f5a544c4ff1c81041e44d8643020e149c5eb8423151139c62108cd29c9f361c734492381ba393a1d6c2e30eae143c3d68c350f5d05364918925054624a41d6814c9cdb22749214deb9bd61132733c0a11c81398e3908e62907b20f40d34e5f8a8e041a72ec34d238a482a61ac2eb0de6003434283e91412091c25585e90e1e1adc61a866d113a026a6dcc3e91b71229e3288c5c8c0b18143e788a69cab1ebc621836a9c8f0d34723920a9ca713e47ee49d5858a09144ea4e4fa36e1222480c9010ab5391e55991c491871a144614e4181ba046c4918925237e25947988da69c6b238c5b34e2b91be238c6a04e259a8e234c6a04dd585c63752350cc2f0d41387e5c688c9171d387617883989c270f8c7094e178eae17a2709c24501a5191e2f094350c8d383631082b29c131bcc0444e079042196a6e6c50f1b9938069918de78c7e379a6f8c20304d137ae009852e9bcf215c40d8e2a9bcb16ec4844ddd87560e0a6eac3a11a9937461ab86de9b9b22ec3a9881b06ae488c15486d30f4d37061db92289b730bc4914443b8b7610ea6d8c63b0a46186444c859123de1fcc1d983b913e24f3c9064daf8d26111a6d6c63f13c536ae3ac89f09b530fb49a04da38c3249e42c84d9f8ee64dec0cb4315a22e221c36983150cd93676545856f07e61fac2ee85db0e2e1c2c270812d077a1f14430874d276d2fc649585b717e21c5c3858d9b904e20743364d978a1a4eaa6cac6190dea16441da87230e2229bc42c890f0eb5360698e8cd29ae714a46604a29913648341a483b324d217dc37491ee871b0c141c68a2899871d1c42d4a89887e11040cb8cc31c923cbc5444d358c7a4f140f0495f92be04aa062c3f90896427c9e986e70e0d02de05b80c5003534ae34386851559033e31f8621113206dc9a4895925ae0d5c36f87db0fce222c0cb87730bee14bc00c8013002e055c12f80cf050a048c87349b78a46186c3fb8f4d02fa26dc53f4d29907249e2693c7450b3d348612f86211e1e2ab268bc74d1099113e310844e9a071d342254cd5859e0dea661c1070a4e0a424f1c61913c5152e32187d2889f18fc4f140af87f218842a5825f008602bc227868f1559326e44086f4993326ec2a049f38a2e194a461c8c30da924164ac83f9120902ae05589f301de14ea646c75302820d5c9be836a9217122c28a86110e3a3b0ca0385910bcb00fc8e444398c1e194c2f287e9125610e44858562990f256496b868d0e161e9445d4c858892111c007942e98ff111c9fe89838d26164248bc3f918fe18d496b89590d1a226430a81b727260d5c3ed89830ee61b7c44581970bee196c2978873002e055c329845d039e0a146ca891699070f041dc86e498ff10843724c7b8c26194a639c7cd06a931c61fc86e498df376c1fc81f6901b203420381910b1531ae20e86e498d318f48b74c6187ce4aaa62ec2d3013e1bf44be893f124e261408f84a508f640222a0c5410b92151262dc3f30fd637aa527c63f1c010cce527833311c623a446b8d908667293c62d8d57119e356a139c2730665316e46488db1ab124ee2dc893a98af02846d380dd059a2402628c24705ce42b24e4c5091391313e388866c989b0e3c1c68b40988b2d341c58b6c988701ac91f4c3f814609141628daf13a930e638f87ac8fa7105c1f6861d0fa530de1d092ed03090dae319850906d5260e336872f0e561f6c8d749178dce41fa445c68d0dd219b23dec7bd0de915865a98b1905862cb2014c6770051)) (q (ReplayFast.packedGroup 6 0x148c3d78c1f0d760122387d1d5051911163878be4842b06e411186390e921e5426a911704164b8c1548771088a085260fc7b1183e2f9696191171109277632281591da51b6641388750db1009601281591cb51b6636785c2804b02d420a83e91b620bc43228085184e06bc28e932313ba009436c8be503ba166a4eed323113218f40dc888d111e277441588271b361fac367824b1b9633f47808ca106ea1394a164c27816a0bc47264783a5ce309a3bbc2e3048e0fa48c581b4850f4284143477187d2105483b819b06323ac234fc6a703f1166687e839723261ddc8cd43978ee21e0c8ca418783f207749854159816a3c5c4ac81af25da37840f2828f069e05642d08881141243cc3488f2915f9056605a8f1707d2061c91489590fb63c3c0d78de925da37840db828f072e091c20980ad1b3e0c6431c81590b310e5e1a786450a3a50fc87c8b0d059a234c61e4187816a3c5c6f492ed25ae0a0c12f81af12b2378497f81e505c6061c21886210dbe3c3c05786450a3a0d3c5f2887d08ae12d211dc5ff0bfa2dea11cc18926ae08ec11c83970d3d3ca631484270efd3c5e05a828f1e213c5659e88c916753c4658988c916213a5e8e28a0c9c9b0a3c7564be59112223434386d90d6219a4502469197d6234c5f2401f850e1a4400f4187a6522acc0c34e2d80c64ee2348c28d0d220a1a6d8c4310169367e2f7928707a1364e57988df15ed33f629492871c59301e4698b128b2b4a1c2ca859908b2481a2e7cc0511b6301a0e7ccc30f4a19b43a68742816b073c05a871f25ae4ae21aad3a319fa233c5ea8d3f1a020d542e784ce99fb33f45e88d3b1ab2189c26741cf839e191419980b51a9714d40c74cdd99be236c66e4c1199fa236c67f41cf816a073c036c35f0bc637cc44c8f3500d9133e30085ad099d073e0e78c111a4b00ac5b84c31890a11e47cd4c11816a19146088de103fa02d479a8c1191c64b7c0e7d381016b02d40e78abb154a23945534abb91d223ac55c41cf816a073c55d8aa511a61fb45554abb91d6235c55e87ed857a0ef422588231b3d073e0e78aa511be2aa20e7c8eb11c62aea05ac0b5035e073c274c4e911d223ac4718d8a87eb0fd447588d711c6363a0e7c0b5035e19140e78f2507e9073e05a81af11d6235c4718d8f045212749bf82bd1a4a304467383c107f60b243bf8f29237e34544cb83d3249d02d632280b5039e1fb415784e90c3227e40ff47ed839e02d429186450b6e3a0c1fa863b093a4dfc41182bd089616541de83b3077e0f0435d91cd0fda19b461893d08fdb1fb444286850d160bfc14441cf816a23a447588d711c6073c6c68d8b07ee18646d886f50e2649e45eec75f1099073e47188d711d602d47418d8f093a073c6c98bdc839f12747b98bdc816b3dbc7888d2d016a352c15784e923f239bc7b58f151c9a3d9c60181cf1ed1352e05a8f6f0c8a3a5c6a583f49d2f19147924e4d91ca34cc66e8bd1180a0b341eb4d3999f6354469c8bcf071a347a295ce97240913a627488e511be355a274cd5111b6354a1fac3f51192234c6a943f59aaa237c6ad40b5816a063a0e7c629084d02d67b78f11257202d40e782af855e233c4698d50855f35544728d58839f08a406a859d0846277c62283a527461cd4789913923c644fa05ac2af093a18e43228d5511be356c3108f0f0dbe115c0e780b50186167c2f6852b0a3a0a4427441cf893a355446f8d5b0c421b7c22b80af12b20fd432281cf1d2e393443e93cb0a3a12d2726c49d1aaa237c6ad80af1c9a34fa6c9c8e311ae23ac4748d931b16363478acf1512b24b5c42687132765364e47188d711d63dd473083ef11c623ac8fc8de9057a112c6738c111e2e065c4ba80991b253dd66f48d8e97bb47e441182bd08960ef45ee8d9fa646367c6e84bdd97ba339c6b68c1105920f5a7b7cf6f031d3dce11491f906ae0af42258b5b07f61d643838ce71a2a3044164877f07a64a727b7c8e311ae23ac474864504023dbc6c589df1b193dbe24e8b989ed703542ce882d032d3da666d877f18053d9e6a885af1a713d5631d93709e9b1ebc3d686d124453d1e78585709433177450c4f438c7222ec3a9858306ed3ca631c8e6110461d0c42b83bf077a0fbc1ab81971e12084c6c98f2923793cf64d6845706ed1fbe3f786d3111d27ee367856e888f111c34989fa9e731e943a143238ff20c8a79bc5230b2a01bc98c42a984460aa2775c61d2811390e3ad880292bf17fc3008bd2906f20dc4af486d87ee177429486f51dd647ba1bbc48b0a16139a01ec03d2579069638f892a80db18e4628835f07ee4c8c1b185dd0fb626b415488270da2115c3628e430b3e01b4436932906ee069279ace150c720d7c99183630bba1f6c15489ad104e1b4422b86c50b3e01b40d082389a7b232469e4f3189b615fa785c1bb1e153cbe24584e70dee065a34cc4fd0a0e2dda10ac2150d31039e0738a409e5b43041a991308413082464a4f2ba71228f2104c1b70c3e032424582089e53226c137842105fd3c9624e81fe9e470b2416a8b369e2b18841fa8e730ebe2ab436786cd1ae5311678a8c4516a53c5e28384fd1e2d3c566228f149e3f068c0ce801a9e2f238c6b64f1596ba0e4459f4f139e2633f46ab87cf1a753c4e96a8cff0f9233e2788c50709fa34c2787c621104e1b7a626c5dd2475) (q (ReplayFast.packedGroup 6 0x3e603191f90c7202d4322845505c60fa42098433048e009425581930ec609d420983a11b3e22b48f6859f10f6165a064c00d106e510a039c63903120324a16406380e602d40318287066e009407c407380c602d41788645050e05ec03981f882f7088c31c85b70a4606dc30d817b1c16026c88b855f0ac61a5c4ed89310d1227643b884d10f5101ce01280b500c60bc41f48415086601cc1d08287066e03e67528ec480e702d40318ea5004a0a1c19b80731b723b12039c0b500c63a940128287066e191476282f107d2105421981e50b6e03e40428073042a061c961887924c1085617883e9082a10cc11185b70c7a079429181e1042a1b4c43f82a90ed6177c1898879121e0f1438743138f261e7c8734215844616dc1788c1f088a08543d44287804a0c4c2318287097b292c4678a4688c702d403182f104b219141f48e1d1cc20e841de83bf1da6371c5348e81135a398411c8edf0da21f52189c645062607e40128063016a3834143842b94920d964648a4a8627191414380b500c60bc401283e90c7a10540f2843306263b1438f836310da30f42e2836503421a7c980859709ca39aa1b2c0b500c60bc41f49245062702d41f4806305e248a420a84330712079414380251e6a0c4c4648a4886272b0c54f8ab11532220c52f4287816a3a9403140f98c72088c07c406380c600944f640f9999e03e213ac27511ca234c5604275957a233c55c40c98312204a04dc89f1e39018e05a8025051e018a041c8270d89020669586d480c729144698a4a804b02d400a82e30626398c06480b5002a0b8c02b83e9082628240318313048e0094322828703f202041d3809b016a005470b83128103282420982e3048e0fa44d0810b04ea38443a592231ac212f42f48c35061e1b0c3d7808301010a1e7368c2f074d032600a8e150625007e64a80c9003d018e1238063048e38b4143408b91324b5c310808a862700548fc8c46849347e47564015804a00540d780b5049209ce752819a8493009400a81af13b9084660788d3182d066e63a8312802b02d400a934b004a00ea0acc7af0f5a0e4c34284570db504c660988e5182d022e3de86ce80bb1b9c35887930ecd005604280150262015c26f8025016a0fa4322821100ba10cc76983c308224aec0cd405d802a1394098821100ae18e401280b50c8a01743a7808b02b2488c9308f1126020d8a0acc411113a20c435e93c28117009400a84d909ca04c410880570c72137c02e874f0c8a022c911889d0a5217dc2818793033626bc8b7854f0969022e1d3874f09ca18e493086db2602199436c868b208e477404593c280bb005427281310422015c31c8025016a191498f81590492226402e820a849310ac1f486bd278620e41b2824b0ecd084601280b507d2105c1148cd3191210cc63083a6833726bc27281590b8a14a4a164131816a04c462a415989ca18e48ee89af278504c66d8801504da137c26c875f0eb208a405a83e9082e26bc31c885705e200941a7864508aa4fd44ee9339092607e42e2852a8217082c1f48aa3086500ee58788cf162500564f58025016a0fa43228c271da61a7c1d380150d621b5c70286da802b021409884d50c8a27ac05a83e9184e3b4c02b8025033600540ac8239074e084475287490e9e1e54139828904920f1401d803f068e4ecc0854273885609ca108c6450a3a04c20cdc1310c8a27ac05a83e9184e3b4c01281f908561a9c922819b04220a2c3ca851c8263021432289eb016a0fa46138ed300ae009440b801503f210ac0ac924502621d3c3d8922304ee30ba098c645016a0fa440b801502b200940fc92450c8a0d3c4ee93f5132217147eb410b9e2a01e4098810b19160a5c7ac84631ea5322e7bb84631ef1042e085847d08ca408a098cc8b02623d42645c10b204211c480f4c89882e36aa613c0b5184e3a947068f1098eb232476d4c27988e009405a8639082e215c1f4875f0eb2309a4f5c9eb016a31561788c47804a279a4f5c63913d602d4178802507d2191444d841710ae1d643d28c4718aa318673789dc98ab3c040fc4c478eb218e405a841710ae1d7c178802507d2309e99c89dc93d702d41788025184e311c4f3c9eb13cd311e12583bf13e239bc05a82f1004a2772613c271049602d4178802507d2309c3b38c3d016a0bc47564c3da3de170c30c93ac984f009405a82f1184e19140fc827125ae2772613c0b5004a08a431c82f103ca27744f18b0f11ca2f966238bb118aa0e3463a49dd93ba239446d8c8a93bb322446f8c8e93a718e426f8f46807b0b8c12383e90079015e0068057106f1bcc47a4493913218649134171913605c20cfc5fd0bf6357a0cdd077033634d4249819e8db31a148e546bd83ba2acc1f489af1c42019c6308e3b21fe462a295c83720c63cb45804313973e236c5ce41cb83ca14ac12f41598d4e07e46bd81cb00db06741894025816a0fa43228159004a091c17192290d7a07e201ec1b5007a0a22012c0b50c8a0fa40ac80251da60bc41478048804b009405a8f17051e22041b18049980e2c32012c0b5004a0fa44ee81590c8a07e478b806d016a0fa436c802524520e840d7828f0c8a105428e80488dbf2d845a892f3170d01260dc80490dbe274c0ee8c4c8db3207436c49d38c7207842ac819b1ded012631c859b08ae07744e980488ee3) (ReplayFast.packedGroup 6 0x6e408346ef913a2f5a274c4e90ddd005608180148e0f0fdc5b446d99be6314236bc01f16111b561718d4c8d8b18e445240e387aa038a29fc5fb0a7d09fe9e98706805b00b413f46bd87c21dea118c3ef04611a7e30086488ccf18648ff46638032123c4758b7686ab1f843f98354816b00643228667016a198a333c0190ba2123a31ec3ff08022fd22e8c8e911d635aa05ac5350169165e47488d70b272e5429a8b9c8abf0ffc201840117ed025604a82508a3b0ff439f44b399860fcc0c393b30bba170c38b93b70f4a330204bc0970035123e00c8b6286f306c4247418787e64ecc37a401989ea12cc1bc88d711d2238c475801919d233b49c08ce680330de446b84b3167a0de447584b30032191428e8187166d14761bc88eb11d212cc00c8645016a3392259c01906f2235c47184b3173e12cc47588e311d213665cd9381172d12ce47588e911ae12cc57c88d703be23ac5cc8bf114b60ffc5c385ad04f32fc45c386291e52192452589cd139e46fc49481d901ae144c13c8b51236a136456f44b38a3a4e0415e83b308962ddc1ab87ed09661d643838b230b86382456c451d8c8a02d45ca437980320de226fcd3d1a7d13664ac93d30e9e0092259c7e70ee50de61bc802b16de2dc446d88df16da4e045b543798c8a0de40e68b7111a62dac80a895927a607fc3a786d10a26009409787ae86f340544ac92d70d1a030c5b588e50ee62db21aac9ad1409061e68193d303f502d63a98cc30e864cbc42683b3267207ea02bce6f0f490066322801906aa0ccc189801906aa157c00c8355030e093402b86a701ae007c05a43558a6a0d520c3c0190c8a061c199831306f100c6018864886f300646928187830e0d5624e84e8830f108c0798186832b144c2ac41878ea6144c2c98a4e816b2d8c5b78a3d187e2c6a00cc0b5030e006446b8b3c8033061c05a88990c7a07440dc864511ae23a41aa8379003e12cc1a5841b03421a9c4158201003218849c992d712b22414693868d0fb617b40ca89ad276e115c3688e370f4627fc03c44b380ae292a1bcc8eb11ae03cc0f186a706f22e6428982791e0a11161ff8adf16fa23f459443799e6a2e621aac0b5030e077a0cac56b133e0bf428e90532206205450a93e1032906d61618b22830f14d424e80b502eb23a407bc8eb172902d659788990c7a06e405a8187036a0fe496b89590d1a0d5438583790836068435380f701f600649c181751cda02bc25993b708ae1b4417b8c3300f10de602b8a3c86ab06d496b89590d1a188405a81870b2e226431e81b90c8a0abc17e872f2726124437384d90bee510428e91b10af243e41628a7c836b4ae40c3c0b501e6078c3538355039a061c2898bf104f22d8c5b88b1b15a22d4c5b28b411126103412281b4830f061c26f84d90a662daa0e6c1cd16e10d560f182db86f22b4205ac0b507ee111407986a70cce0d5479a81870ba20b6c5b84355816a0abc38f82f30a260d8c1af87ad0f8e18643a7874927660d52333c0b501e61a9c222849d0a6a3dac4fc8e6f0c3234e430dc8e518c505d631088990a4605d404d8d271a52348226ac4d51a01174668f88d31a45165e4ef92b88ac72c544be8aca8abf337c4648ce08a9f099c295d1e90c91137e5e788d317a9136665988d3197113564698cfa891f0f741828e9c88c70fcc3fa85c2888b078c05a4379893a2db447282290b3a03545b58b53106620b43a393b71b462d941c68b4107e64ecc2e1431391ae238c24e8b9e85b703cc449840511a600ac5b581e30fa2144c79a8ad116ca2c6c12281b5168209e62b78e6115161c5c4d68558836b0f840d883051179030e45d882d039d015e0da80c300ae07364678b6c80af007c02b81b501862c6c0e6864504f203e45b842878bfa2494493896513a2129c2e8864884f319141998cdd0a6a1e742e741cd8186015c6a586628187007c61981b500ae073410a8893119233443228b6f1cae030a10ad38116e1073600f8b1a81872d8c5a98b2f15a217f405182451bd24b5c5a086f3018506d60da81cd03bf23a446b8b9c839b352c02b41b580ae007c9c088d711c605ec3228b7d1652028c66c8b3d040237a496b8f050de60b6a0bdd381173d015e7b7805702f60abc32280f8832734c44728d3282f713a402bc01f1ede022c3228f2502f6061c2fe80571126234c6688cb319b6347c051824504024b5c4ac86f30fd633ec061c30507b609e202bc899003e0bf402b86390c8a35546708cb90a661e745ea8c0925ae25641fc862100fe1fac3ed870711161bac37392a5018617da0c3cd3111a634da0bdc6451e4a0fd207ccc810401030e0ef8d9e8117022c66d82d3192d022e16682c51965018e1c78b2c806b0b544cf82cf1939006631083f9037218e401a93030522097c7858491003100d60198034808b4b2c02240258fb61f9c502401f816a018c17183e9082610cc1238645004a007c3c181f8804b022c05a80630c8a38540fc8e0d004a3d54215408b816a018c17183e9004a022c114922904e9022e031802523f209d405a80630c8a03e407f81f901fa18e422a82e307d2104c21982470742367c061808b0bd2123c1bc91ed0cc2199c2cf872b240e02b2045c0b5004a018c1f484130c8a07e48fc8455048e1d8c0458eae8187104c171824707d206d42808289018607344e98d85043d)))) (q (q (ReplayFast.packedGroup 6 0x9cc146cad911ca2b6a139c0190126020c01884f50c522794310863b13c60a3c13980570a7e19244e7892912fa09e659288e51645015e31d841710ae20cc41689e50bc60bbc02b86cf0496042a139c62913ca188431d89e3051e075c05a853f0c92273c49491b512fa2c5a0ebc41704520a3c1f682ef2455024e00a8019012607a457c4093803200c41398083002a09e46f484f515be37a431481d125da024c0eb8648812739842d08b99012614cc41389fb165109e613980830062005400c828d0c524bb45cc8b8716a213ec267427393ce020e018801905ea020c147863b24e208a4275874d04d312cc1d34083803200c40f4801501062be4976872b081613d413c4083803207a400a8af9003200c400a826901060a7459440839c1a020c56f42698c5224a44e78f5709ea1922041c2f5066e0d8c38f8ee30f8e09a45a88e6f0fc6144c0414269970e46d40b4893d137a198c2a04083935a1eb2018c015003200c40418269051e09cc6b888e51ad909ce46f88db1ad509a66b788df1ae9020e018801500323a945be40318032020c14780311d5902564be80a71d9500c600c8083051e00c40f48ed480630064041828f108e00540d9862908162e7c44880951652091438083e309ea09cc5b082a903de2b7c4be80a7127224fc4948e4b131a25ac4c289cf0f6e09a401884a485530a3c1228305076246ec14ec97d051909ce17a828f082220ac1cf922903de0ed456f838112fa0634a27409580320bd400a8273051e36e431481d105ea2d442898095170e13d4267828d83de2b7a139c3a107320ef46e3827283330f94732848902c202641a18199051909ce7308513055208f20d0c1a11992239466641a191be236c66340838106277204dcaf511b62bda04bc1e917e5020e1398018802b234c00a8b7706ea005400c8097053a0d6c041809b0342079457641a1803200541ba8097053a0d6c04181a1048a10344498a3f16aa2d0c569830507b60de20d0c01f1639026e00f8b1d036628fc5aa8b43013630b2041c019012e0a741ad92ed07da0dd400f80152512020c57681e501a2061404281a08107025c14e801906ea19140e881f925ae020c9e943798362114c9ce4375802a234c5bb8015081a224c00c82f5012e07a414e92ed25fa0d6c1ba8b1d15da2dcc5aa8b43048a06cc1ed8305131a24e48da876a8137026c4a3437585ea0d562898374853b00544678b78812f23245bd8015a462005404b835527a64b5c00c81e5053a020e3a7808286ab0a7400c809703ca232400f8b27149222d43ce8ed4853b00640f78097802a006404b835b06f22b1c00f801925da189c14e897d1252273c00c92ed06a90de600c8015012e0d6c97682f50a260dd45638627053a25f449489cf06ab13d4a1f8648853b2c5c1aa8b1e8343105441581a10d4e0e7c39f93cd053a03ec023924b123e221a1bac3632646389461c435b8fd639842b783a104724edc3d08827110d025e00a840d0c4e23244498019012e07a400f835b09ea2b745938b8512fa16b4a2b435b83d2007c20a85230b6e4f541ad8b4f15ba2c9c5248b5f06f2258a1adc2230b6e39841f383a10fe20e643f78cbf111e26b433683c50f42328204bc0150c4e232445a801915ba3b541ad82f50a26025c5c28375164e25f449484f50b5a4d1a1bac8c9170a189c11e8355169d025e46488b51daa0d6c27a809686b7007c524879d164d025e2db8523036218e4206862711260bd42898375012a2d7c0398b27280609144be8939237e28944c6855b1e9e035c1ad809711710dd62db841110560e7c914888d1e6e0ed4925837e86ab13d4267423d9cc2111c7a6874f1dbd025631c85b70b29005600c801503ca005446780190ad6025470681ef047a291c57a84fd0f3a1d0c794423da5ae1bcc7068899136e1c3c2438a4709fa08f43ce8b24847b2fcc5ff8245058a028c1ed89ca812b232446780950cba07bc75e409b881a224c99d409583de1b5a00ac8cf0c4e232400c823d09fa00541aa8adb17362c944be879d12522bd44e7809505be192204ac3ed113210540dc89910c32124c04a91ef0dea026c24383d10de649e4253845712ca273c32485a118d20dd49e3465d982a1e746664355814602845dd423d881a233c31388c900322b6c5238b9b05ea07a457a851306aa0b7c27a823c86ab0fb419b8619164a1bd44be83550cba24e214bc09123624e0a04ac6190926026c04a423d881a189c32286490d4a27340c691bf0ab6171406b8def21f2116422b8297047a43023b8cbd925da50323b5c1ef15a516563b886d30552398440e87dd0b2a1f123a1cb250b5e2c7a14ec82b073e26e49e4428b8e36306a09ec28b027a1ec214cc1291409025e14e90190532405a036c38100da0f1404b423987da1fac2b78df307320e841de8ee481271fac1d0888881071b4431c8457010608e497e82370f46024a39fc1a100da3922395c5ad170d075e31c89cf125227348df8af9170e2b7c314840b12fa46d40eb8b2916a206347308a8b13f6177422b88270b3d198e21b8b868a7f02d42d7848f95b62e542998b24816b2b545c08533163d006600c848f016a23ac47488d711c635b46b893811ae902d624780190cc602d49c088d716f9022e312853e8033125400c40358116040c01a4045a63e01121cbc789072d1c3e0db92ba820f) (q (ReplayFast.packedGroup 6 0x53637d8609094a05343628a4b01422b7a0a6c417146619f40a68ac68cfb2b2c59c8e690d960a3c49c8b2d08b62cd2252c6fb07d20b8c8fc8a4b173a2b7c27f8e691baa48a40508939127e2d445b08e4b237e26143e78a270f8e12945c38b8f086a19f2362cb3d14960b3454446a1a61a2e5c5bd81f5149207cc56e841723f22cec0a682d983da2bda0a6c0dd059a02840a682d88d2b1a5458845a58b4a3a3a34acb0311c22c32349d1f9166d171e06e85c68cbb0e4459545e99046196a2e8c1e715d90dd61ba88c711aa2dba1bacb6b11962e5a18ad2d70e2e37843108cc307f206dc44d841d0b2a0dd418a45c58da619b22d9cd2f11d6358a2cdcd0711d233da189c59d062621022caccc3030e164e330859288c720bc53793b708c5164e3a68858847308e473c40cf87f21f44067457385da03c428987571e8a3c9a2a0c3d507fe24da29fc939138216ca275c4151c0113867158d44827b1c041f1809481d303543a687470b3a0bcc38f836301d2368c3dc813d10010c4e06a87470d56167421181b911361ee43e0836307a209449c18312866b13f4794431590b21d3419a9341276e39b40468ef104a10956186841d104a4b6c1ce81330e8e1d3418a85bd04a912ae17a825889332f4c46d8bd0832b03cc0ca440987e61fac2b7839d061a3b9211cc2f504710dfe6a388cf1a850db61fc86210ea6360428991ef11761ee49db86b30d7e0db43d74035806a29f21baccc31d421c5c8f740bd817a29fa09ec6950d0e04f21a1c75525b61b02048c6a101220944189cbef02550c3e1cd89e885570fbc3f5856f26461c4c27040e986c6330c2ce80d50d724eca058c2e511361084187824707de0aac8d280e9142602c4615835885bf1ae43504231913215cc11885e31bf10abe04c8499068500f625585e9007a08cc36742739a124bb4689426985ea4bf212ac88d07020dfc3688cce849f280c1e782ae832717440c9409385d6104c9c28dc104e5005658284f50029009607f8268802b0054049841f004a0fac12782db093a277c12a42db85b623ac4698b7085b72e6446b8b6a84ab0a740ba82da849f009400a823f051e301c0128b0c847f47e44f3405b996623a46634025812600543228f5509d6007c07f92e70eae08fc189820112b24b5c379824f00b637a401293fd1e060e8c12a8a4b16522dc433182cf1e0a434212ac8d70c4e2c6c51e8b6501461282127cf550ed2073429f88e90b2508fe04980150eae4b9c07f87b3003e3d5420f864505d607946fb8f27277e03441db824f1a6a10cc1b887a9047e066c1ba82550b8a0b7c204453f919e235c5b64409810a386a11fc0d100b604149fe8185047e3bca189c19b00560c4c5b8425587120bac51a8a4b145e290444988cf014e291c97e8105186e28ec51c80e708120c1412a8fd889d7024c00a80f10d4e09ca049c09315c1129e57988e515e90fae75682bd13b9024e00a91f901250a165ad88e516b9072e347869328a505665648b19162e0e3458f40939626234c58680930c8a07fc049801f002a1914175803b07d60414788889917e20fb422a81f90676256431093d31d5621d444087510b36072c97888430d89024e58988d3161a235c3148015012605640e6802b163613d45f88b65002a0bb42fe84a715a225649e987c70ea21b443d79441050a10dc32481611932273a253cbf10bfa25f449489cf288219220acc4f5002a05642fe86291192233c0f784eb0c92168457d853f094e133e4a38929099d129e1f6833b03de3d3c0c685410de62b1c2fe80a712fa24fc4c284a7090e18e49604541a6ba514c43a8c4c8a7f00541ad815985da0562275c9cf1252124c0828453099f25f45634453964e2b2458b92ed08a5124e592897d15b5024e46b8093039a1b640154453a36a2c7a108ca6311ae2982098c2110261111e46b8a5287d70fac91443b58d0a1cca1bac9911b5208cc1d342738eae09ca1adc2ed0c721d5c28992c10f5e1eb424886d30e650d0e93f825e84e70bb407a8272865f3b5c46b88e318310abe1ce82308553303c4748c02853b19141578d7f11d223ac6c642738a263c82134c7571e41084645a88cf0421056607a87570a2605620ebc30f065e1bcc392800d156e30bc05880ed0569025e1cd86d48127104c123938481072b1457b8ae7268a2bba02bcb3711ca2ce2018cb3d11a62cda00ac01515f9006659c88cf1679005600c80150bf217f42ff8031051e27946b888e51d4a35b2018c0150bf617f400c803100ae4bb45b94057802a17f402b88cf16f9015e2fe8b78806308ec00ac019002a0a3c0188ea5012d00c600c80150c7649c4114828f0062015c04189e513c618840498ea5051a0b1412285330d7a1bcca298b951ce62f92049c28f003e3a9413c4083803200541478ea513b9015e31d841710ae20cc147805713ca278c31080831d4a29642998a44810708a400f8a8514f62a0452688e5071a2a0c2598a7880af3a947684015802a2c4a018c0190062015c041828f0126025e5bb88e516f1024e31d841710ae20cc114828f07da0bd41348ea88107015c00a8b7c80af0064018808301260a3c4f2862104e6015c04b88e503d22ea204bc1e9174d015e1398093003200c4041828f053a239429981d700ae025a0ebc28f03ae025a14ec1e915e509ce00c809300622794310828f0106) (ReplayFast.packedGroup 6 0x37c15088b911f61ab432f414d88160f4c2228429133224a4468849281930c6c16086790192042e5978b1504322b2a064c40b0192042c58d813f965204764688b24821724bc58140c995a2031656f88d115b502d60f880b5018a2dbc5938b3b15ee2e6c56e8401058624bc1c78ce316bd0316661851b042e184c57f8991030e19a433081cf0b8102d60f880b516de2c9c59d8af717362b741c8840111f902d618d81f10a36338c62280b501922bac5718ae505860312064c31b074a31140d980c90216101c08e8b6d164a23f459c411d8216101c18d822f071a04744778159166623f45b2411d96ce2c8447e8b3482172d4c200856116a624bc58c40c995a22b245658acf05863a2403640b58636338c62281f1058202d4062caeb15c62b144788ae4816b0d74661861323de1c5c3cb865b100e1e945818b01075e2c22056c24708260bc41f482b30e3e0d8c2f1810b215901fe053894b12f901c62ed85df258101b61ff838b060a1a6c2a040478c16029c0e4892e807b2c2c0a6807f008e00f40f9806d16ee2b640388b3681034dbc579407191622e644bb86f303da07d45798a45185a02844a3892912ca258c5a589911bae2e02036c1f3008e00f445881f500da04e4976807116622df45698a3f16862dcc8da8939237e01d6616870e80e301b497681f3027207d4023803d009a1f1c4bb86f3116207b403884ff015a01d41668adf0cfa2be203ac9770de601343e38047007a07cc0fa806d02724bb40f6807109fe22c49fe80ad016a011402e807523f62b9c0408aee80eb0b3427f862f023a01d425a865102ed02d639c92ed0272061405a91fb15ce2bbc0b48437207902d627f862f18ae2b1a056cacb16562ccc040c0a1086e27144b14071945e28e40738a410c16511427b893f127a10dc4c289bd0946174c2a1406d916202d40fa81f3008e00f44bb86f3116207b40368adf14962be430580a10d8901b6023803d03e607d40f6806d09fe01c44668af480e318bc4668adb18ae2ce2036c8cd148d00f602689770d1a0fb4309889903ea104c17182471412032405687bd03e60cc4722803d0632004c9398776808f2c344bb804d0d1a1cbc37586e711620fb444c808102724bb402381f3030a01b458e8b3116fa2b4c5a18b73058e091439c840d112606c41f091b502d240bc49c8e33085a15b2036c13925da061445881f501a21c4c0368b1516522b2458b8b1f0e7205a47f0406d8e264bb409c89770de613dc03685331656285c599406da5da25dc3798acb15aa47ec51782c70c9d011e58288b115f62c4c0fa808103e6034409c804d12ee1a3410d92ed0e5e1bac37486e70de6011c0f684f7158a2b9c50b8aee808f06142098633010a4ff40238ac712fa24e48df8f4f0ab6063406b84f1057e3a1409f895100e20e7c03640b596fa23345bc408191622c4c4668b0e80ff05342688b0d0df601fc5b18b2f16360b1c29986fd15a20fe404089df0dca2bac1fd81f1147a13fc05185c681032d8c597853315a209145b881e715d637ec0f88a3c80ff1bec0408b1d16620f5412283ff016a04e45a188d516fa1b2c5aa838b060a15044cb8999237e24a403f8ad3036246d44c68b730b9a16ec9ce82170a2228fa03fc6cb16aa079c96b8aed00fe03145138b74816b1dcc040c6fb010204e40ab8b15162e0b2c1ff83d308f22b2422d86cb16320e2c2148999125207148da8161016a1f443f4892b0b7615944598a87042d11e60f3891708b72354594415781021bec37e82d102ae116c2c482fd0e2603447f781f701aa108c9ef8de71fda1a3c27b8fe71fd2194423c8fea8b131b2c168813903d6144410b85b90b7616242998ae516662cac596936f166916265668acf158a0dec56b445b82ae1bec46a8b3d0a662b7a0abc0810df6184c44c81b703ce4e4c4ac92d70fb601fc445845b0c6a03142fb852f02ae097c0f8942688b707c416886fd09ee23543988743167a292c30180a31c81020604088e71649020637d808108b6239c39240818df6184c44c81b707f21a8431a8c6b12b2277c96b868d00fe1cbc37386e90cb617dc33585230b1202bc0f882fd05a213c403d808100f11bee8fc86fa85ab0b4416a8a348ee7239c5bc44d189a22c323b5cb6b11a22e523a8d157231a11ec7da474395d6235457c44d78ec61b0c26b82b88e7f0b5458144d189a21bea066d41b02ee0332398cb6511aa2e1a37dcb1311aa2c0a32ecb2f0cba2ce2031cb2f00c62ce2350c6a116da23345b846a191aa239c5ce467d8c16399a268c4d10299193e3018e408c1318245978f23146d182616582cd147913463098dd1126a2c3a22dcb2f11ce2ce20a6cb0b0d2a1a840a684d116ee2c7446388d916fa2de40f986cb051e2b4c5aa8b7503ea28fc4fe81ed1272116c57644d18d2a053439886a1161a1bec46381f503e6034438984d114962ca456f84ff114e4002268c6fb11b207d40f9871303da182421291f909a219f4327898f151228ba327c5330c9d19f60f981ed146e19f4572464f946a2b8c58a84ff1ccd134693a876d0d7218d444d81f30e26034437d800711b21e443c69001201a1d64327865109a22ef40178a47164a317456d47138e26028c5dc47258a662b6a389cdff145d05360a68b048e1f07b4576414d961a1a840fa88c711b207cc0a686cf83da2b82252c1ed1461))) (q (ReplayFast.packedGroup 6 0x143c11a80c516724e4c9e98873166602bc3a78e86818b2cbc4688b3c814b018c0528b1b16e228f412282c5018a2dbc1f1870113aa02544b38ad1237e079c6168aea818b28f458d850f0c660b14051840d1126091430986530b4203140688ad10c1625f41f0809500fe0de449e86f3137a47bc2c883f30f8e2d04190810b0aae394a085cad10c162d940c2854509363f72062cb1b058a028c0df898f01ba13e448040a580c602940a6811d0e02232c52580a313aa25b421d89891bae2e1a052c063014a034438980c516522c9c51a8ac90a1e2344592813908762c5c58f80c9830a3a52062c0a50e2603441ff8063048a0b0c06280c9173e2b74449850f125e011c4688389169e2e6c21d8b8524c613e421b8ff68193184c38980630a1e08d4064843b02161bcc7488590821702249bc8dc315a9032630982c3048a0ffc064889311a22b6c04480470de647c45a640c995be2e74222808907221bcc8f88b50818b0b0c12283ff149228bc52586130c16022449788930de607248f783f3147102960f3861500c602945948b2715c628d461692d7128e1bcc4b289bb046a16844688b25272616e458f8b090c0613e46eb84370a3e0abc25140a580c6029405180c501922bdc96b93930de62bbc6e193788193037405182c30c2a0ffc11a85b902b22c22062c10b014603145cd8b9d25ae30b43798dfc818b031437992d702ad031606e80a305864de44b6890309f2046a052c61500c6292452592d712b21c2c319850f0ca62344523827f10fa1d3c745406380c62d8c58e8b31147e0294062853515d9031644882c307aa09140d980dd018a265c2a088dd16f21b2c5aa80d31b420322062c1d3054610745aa40a596c62c742a68b7b0586277c18a8c8715da2d5458480c506f646fc5a18997027215041c78b7880c7018c0528b2f162a28dc38093870146237459c86cb165a0ff40e28563159624fc4978e4b12d60e241c587c704ca2cac101942919a507160f38ae5165e1b2c59683fd11762ebc9c0843b100e168458484b7166502960318891014a2c6c51e83e3048a0b144ea89670a6a334c575841d01ba074c5a940a58a9a0ffc03181e7014a237459286cb16322b8c5d788bb270210ec2d08807161212dc58f40a587b21c0416188dd038a1b2c05280a313aa259c4b691bf13124e0421d8b091b42375c57740a5946228ec0528a2727022c220e2c24511222bd452380dd13aa259c66981d3083a2d72031c06316362cbc2a68a3d058a028c5b789df190e2bac584840b01ba056631681ce80c7056459d8b15146e4e1c2a68a3713be0c546438ae5165a2c242008a2706f646fc59589970272018c48341598a6a05640e2820f164e4f4c0fb420f82b20ffc16181f7038a211c3b493d314922bdc05180dd09f2134c26c862d161107163a68e0682b305645938ae3164a28d416481f7062a321c58c8b0906f6204458b8991163d05660fb850f038a0b0c1ea83ff02b208a46438a4917362d7c05180dd09f20e3c4cd811a838b0b0c1ea83ff15ee28c457a831525ae028c57486f3071e0b749bc415996120b0c1ff80c50c5a46fc4cb854102b2071452480a301ba073e27c84d2838b0c544c88c4482b3185431a85c10ca503165138da114760c5452440b5961600f405a80c502b22d8c4658b7c82b300f458580b5018a0714062815916061c0404488cb03e22b7a0e2cb2f11962cf20accb1b029b232c594411d91ba232c5ce40c583d6031458240c9a7022dd2062c1f10a36031436580c9162a158c5728acb165a1c0449c80a7237e392c51387c7166a17a42dc82bd1046340c3a383bd110a1f142e240c996061b2c0f88afb0e0202245628acf014a289c9c08ad6814b22440d9806d0e020b0c12283d907fe251c4a68969143e23dc07190a304c625e418580e101be029434088f912ae083a062c0c5165e237459c40c59142031458d8b6d15a20f841228701014e025472582c10f922d94477875319a622ec3d687af083a19ac1da40c5818a237459240c58e02022446e8ada816b2c2c0f58b0b007a02d4588885b03e22c1409c80c515d62b8c57c8ac515ca2b9c2af824505860472062cafd0272184c28d80c516822c5c56680890de639647488234818b184c49d80c516362b445b3860b12fa24f44de843b046a2d942d081690729031606282c315f5031657d840b048a2b1c0238893162502d6585803d016a2dec5b18b1d16622de431e8aed07aa0b0c06288d116f903163098b7916c6330c6718b55071e10a44cb91bf144e2dd43a988bb1166213493440b5816a03240ac861303e207140a68b0307e647bc37980c5011204fa0e2cb4116a223445a640c9816a03220accb6f1736055e4688b9e819307c40648aeb02172bd44688af881930c6c28d80c902161974205815702b22c6c5b68ad116e225f43178939237e28942ad8855053622e20acc39105862c920abc15716362b445b880a7048a182c44981c882af0e445928b9d15b6091408ec893008d042e085811d029b2cbc59e88d116710476205811d16362db45688b7112fa18bc49c893d237e28944de855b053622e4424885310122d9c4778b6502d21f5a08ec2c3023a1112085c10b0366102c0a68b1b15a22dc41ed824512fa025403f88930c5e24e48dd86f30dfe1be410283b1237e28944b787ad06120c1c2ad873701c2) (q (ReplayFast.packedGroup 6 0x7cc0fa81ed010636e47528b130c5e2c44207843b0a1e28ec520811b0b7208f411a81851472039c05285dd060a1f3c732843700e645141a9902c823736e451d840f16124a3c40785a4819346ac17881f303ea020c6dc8ea516262c4420781b3112610ec2878acb145e2b3c56a8c2d128e03242dc823d046a2b3405285dd07be0c1427c843700e623dc85c829521c50326567840f161203240c885a4810707d40f9808281932b3c4078ad6810746ac0418159235618bc58880c9118a2ce45238e69021f4d446d340c9918a2b6a041cea5162501d60238b0b007a043c064811b01062c740fa8a3f00ea07cc5698b7b13fa24e48df82eb03da053429c8aec8107046c064807503e607d41758083159228d40e78b2702ae39a2041c07505d607cc08280c902362b1c4be8939237e07b421d814d0a72020a08dc07507da184c19d8c9b0469032603a810503e621945be811b0876032208dc1f310ca2b7c08282eb07da4bb402692fd06761f1c1c486de821f011c585803d00ea219408d8041163a01d40f98ad303ea28fc04f886516fa2de406882eb07da184c02681ed06761f1c0878aec8237011c585803d00ea07cc0fa80d110ca046c5928b29027a2314593413d83e628d44328b290e260bac1f68613009a07b419d87c7021e2b8a08dc047161600f403a81f303ea1c4c068811b027a04fc0acc1ed15ee231457a413f83ea01d40f980d10e2604f4175813f12fa055e49c91bf0ab6035c0a6c6330a1e1d5c27687af0f5a12441da413f95b6231456e413d83e60bac1f68613009a07b419d87c7071204fc57a8a31158a25f449e88ff0a1e1d5c11a87af0b421b1c042813c827f25dc38b83ed0676184c175813f12fa24e48df855b01ae143c3ab82350f5e4ba41c9413f87da0cec02687c70c2607cc1758a2f15b6043e1c4850f0eae08d43d785a1010a1b1c087855b129223fc09ec86f100e22dc746813d1fe1046e0238b0b007a01d40f981f50e260344175813f0a1e1d5c3d6811b0f5d04fe4328a4b05d60a4c21287691142143c3ab808511da28b44fb86591fe2400c09ec1171e9101d60fa813d163a2cc451f824500e904f60fa814d03e604fc0ab8159039e07242528245058a10940f6898f027a2bda0acc15703da2b8c0e28ae482af1c4c0ab8159162a2cec2b18a370e0224fc4c2843b1bae2cca0acc62f02b22b2451a8e4f164d05660df8a49145e1c0408e4157914204e457e862f02ae114c6c38a34829b053458e8b31048a07d451f8075858a07cc5698ea516fa05644a3807482b30f8404f892912d227f41338b7b0de625da0a6c1f5029a07cc0ac816f039f07b4571416f82b210940b781c9038b25dc3798425048a263c1f08095058a12920b7c16f131e07141f08245058a025438082d8839307b4572411d87c2091408e8a3282b32bec3178158838b2cec4628b38837f369c4a3892912d225f44ea8adc82df29244628a4682b32bf40abca33099e369a0a6c1f5027f07cc0a68ea516522cf45258adf173e0f84380813e829b22c44bb8b29167a292c56f86f307c204fe122811d858a025208dc49f26c503265948b9f16a22b7c9a28b86814f485c58040658da61c6c3d8404796062c2c01e8047014e46ac03240a7814e373458940a7961e46ac038c8dd1621018e5378912808f2c2c01e8063160a2c0c023807100cb232c588404795f6019408d8065014e01c4064813903ee2bfc2018893083e2b1c023892f04860e241c58b010a1e03fc3d9875725ce0e4c15f8373269d03260f392d712b24e4c37987c70191046e1678a32819328cc0518b0701922ebc30189b30b4216e44de843702de2c22064cdd7160d03164658b9a816b1f8c9db40a7814e01c64328b1280cb2c140f5886500e22c6c5b88aeb00ca2dbc4628b6d03e22b444be8939237e156c06b835b023501964328b7103d62bac309806503e22b4449d811c80cb184c0f58aeb10ca2dc428d8b6d03e22b444be8939127a46fc51289bd0ab6035c0628b4100ca2d9c31888ef0ca62d942d081690f9a1f5a032c62f081e0bb4404822f06ce22e45a98b650e6e10643d6806505761c2c11980b480e321940388b290192232c59340c980e207c456481eb0a36184c064813912762c5c590813f029a2c7a09fc60b10ca2ca40f58ae30c5e06cc449851f236a24e42ec84870c664b02064c865027d02969fe925d0f6101c60f880a50192232c0f58add15ee23444be8b9b127246fc2ad807101ae07ac49d811a819307c405281eb0c26032449d8ae1158e04764be811d127105362dd8438823b46fc2ad80d70237146c3ab839312a20192085c30506c1032605280a791a22c3a052c86515be182c4be80a7127e261405240c585da0fcc37a91ef0fea1f8c3a593b70f5e1adc03240b5876e4d02052c2ed0a362194319875701ea4b043d6839300ca121c3798951095223bc3314063961600f405a8063014a2d8c5be80c9014a2c7451f8b631662018c5be80c515a6027c06882c311a22de409c843b16862dcc0c2816905ee3f62062c0c50193232c5bd40c5947e4b5c37985d111262c7416183d5048a06cc06e8c2d0b62251c8df894d12d2265c07188d104c615045aa8b79063a10245a140a580c602945978b15167a28dc05188cb1676031406888d1167204e45958acb0a1e10ec0648b32818b256430a8a37167a) (ReplayFast.packedGroup 6 0x6544da873708a215d440f411d83d200ac08e41c38be6123208ec1e916e101fe020827500fe070c51f8a4b119e234c5238a451be615bc51a86f30239070e03f83f303862c4c4678b0f0fd62a2c6f9856f0de61c5c385820306a62c6a101c41507420e6477287970f421e8c18888871dba19b20e1c991002a180434c89e705b61fac2b7841507421bcc1cc82c10642080c31388d316ee2e2459182c30385080e00a860116fa2e3c594862500f2070e13e8649068a273c0b08929038501fe00a8b090c4a10ac0cd8ead002a18041538893081a23240158b7b082a0f9c07c83a109fa02841cc8b27038e0b041f0824506f224a403f8303139e080c34f83410fe2503a153cb7d16e22e7c20a80f907322ca41608701064109d658988cf11a60a9c1f9861d035e22bc6ed8a8b198e1bcc13a8353858a0c82153cb13119229245898ead0336232420688930c020d4c12983e1048a4ea404f82c506420de449f86f3060625ac1308203054e2dba1acc5030c910a9e28583e707420d0419f8e27099a188c15384c686a7232401580f9164d0b0e2d182bf91a62e0207cc4151c3901e62d18b868083010403c8b2a808323a402040e18b46342a06fc8eb11e5010603c80f906a6037c47588e3169e2d345a18b4b1c32078c56683ff00822c5c16180a7125d037e1a9807901f20d644758b4b01aa167435c861d084614640708cc3122a037c38e82bf0f7204ec4008a710f610d661a9807901f223ac4718d150a32190c0798d8886a701e416ec8d716a101e603c88d7167a14d44758b36856b2a2c1fa42519666168c59a40f78e9e122c37789ad27ae10fc75b407991d203e41ae838b05ba01e414d80f680f30e2c16e81e3084a018403c848f16f101e61c5842500c20fcc1a9406185ba0fcc211889b03721fac24e8e190b86035471493df0dce1cbc03a82b50d1e2fbc0d5825106b2018403782f900f10b766ce82dc871714d41c0c8eb06e7238c5cb435da5c2109447588d705b60c1c1ae436793be08021b0c8e911c634621adc033259d03e607c835a86bb2e5416e8b9c86b723ac2cb43539c52376c14e43398c0217ec5ed433189fa2de2190c2450d790c264718d1481f323ac07c429b88460aaa07cc8e3084a03e45a58b37172e0fcc3f582db0ade25642118e2905561bcc56c8b7701122c8a07cc4250c8a235c14d830701f22d42183cd9d1bd237cc120856f167a2ca456f8e0916f90a6e46b8535173d02563178893081609141ed897d127246fc512898d1e9e156c1818309060e06341c0880711721cf439d829b01290c7e3aa81331eaa1ebc3d48c210cd61464399431d8c7e107477e8cd309d1088696c822086334d9c3778f08862b122c30b92412592283215cc2b906270c4c6188750862711cc23f84811f3d0c2e7da93ff08da3e9a15cd43d1f65054e0a992a6824f39bc17282470e3e1c1c1b1835f0fc6177c3a586f10f521eb49d986b7024e0ae2116c3bf049627c20c1c6b90cd9005e1cd830d045a406c94081830456178400b895a85bb05bc1f980d503321d3418941b58ea606d216cc2ed0eae15a2102c71d0c3a4d4c71f85191d863db405d844c81c3187438e85910fb6376c1d98e3f198604b474f866c81bf1c746618ddb1b460ecc3a691e10d661e9a04ac24507b6025403f855b0dfe081407080df12810b2e12283e101290b1e31c8f0b0cf50afe6e784c7262e215a09fccc30b2604fa15ec5131d4d0aee0c682b581e641da159c48b0c3a143426142af87c24d52151c017001e501213fc27f1b2a1c4439187e10eb6216211ec50d04790a5622084c48443088499884ca8433122c10c427f94ca36546d187f30ec2216210ccf0b0c7214344d28805008a116410c426584ca1c443918e430f4a1f8c6b942658c3a50ac5328eeb0fea1d8440141578c76187444c848b0a1a098c78580ef0cf622a437b871102ae3ce2131c63b0c3a2264245850d2756201478586a308b219ec37b81970f4a14a40b8c84f02e1090e98992d2847b267431f861d27561a8c3af86cd032e49e493786ee841f18fc07a820e8467260c7b6421b8e221c8c53742198cf622a2107c7651b2d073e2ed81e083934f041c341c58aee270c61241bf878a0c4415a41b58a2618fc45d90930ab20e4c35f8a288187144c3a980c31d461c5c2e1413f9986368c93c8717027e4eda0cccd17096505be661859525ba20d42314159863e26fc1b341578eb239cc0cb87a51ae505369b5897c827f29bc84d413d8a3e169c639411b958a064456740e9901e2d72064c3e507c62b22052c8c7119a2e6a041c6c90aa6164203ac075036a2daa03ac2cb058e2c6a032c8b50d421daa023c3f30dc9010666180e91cf6167201ec03d1616011c03a83ad00ca46ac59881ed15da3a940fa8a3f16fa30b40208db916aa251c50f89290c5e102c5bd82f107d2143c0f9843b15a62dcc30691b5168638741d0823d077a0efc5848191033101960418db903ea07b417891ab0a1e3a940f9843b162601945628a3115ee2ba457781b10c1639a449c80c9047a2b9c0c280a502d213e419c40c9944a224c2878633161218ac28f881f0bb21cdc24387af09ce01ce62184ec80cb0bc40418db91d4a2c4c287806523562c4406480731cd2393c49c8b2d237e156c7a78a2701ae063458485b9046a172c62687491b3501ce06491ab05e2))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc20580170ad62a3432285bf094e06a415b88e516ba0ce40c886a50f161e143bc879120d241ac83690550d0a3f8a15bcb9516b620445c042a99d4a0aa215ac5fb1e510aa632281f9089e277214ac6650cc22112131c41707320bbc0f782c1048215bc3798ac715f60b2c5824255a81e237c5c0401792e6005a116cb970a0e2922075ca270efe28ea00dc617091603bc075867b052a006a0b5c89b0c7e05aa10ac39b061a12ac78c81f8817b016c02b8031042a02f41ff88e911c6235c07c8307162103e62b58af517362e740b7899116ba2a3407c8b82817b085402d805700621914575840b049a2db41458b6f00562dc412a8263045a251c15480bd03f50aa64b487f111222bac20581b30c8a2c6c12283e311ee0c0c0fd83e307e20ad453f817d16c602641a387011be10a2e6fa8df31bd210245b18b1b15a21f64116426396ca15ac322867315d6095407c8b52849b236c4678b6f16e226440b78b6510222d4a10ac2030062191410a81fa845b2bac5138b52842b1884545817582ea186c5b542038702080a0cac8e115ed064e5b18533163502fe15488eb11ca301202dcb0900b6005405f8193032a0bd428c8a571d4a066c730817b135a1b4c38c87b0832b00540ca8639002a105c3e983ea832b0654756419380b6015c0c9801514ae015c752822d042a066a116c0151d4a08b41b2824c82cb122c285863902c9093652b8a48845b00547528a57045a17fc2fd8b84845b18a46d391bf139a0d7419e872b11922e120b2c3770286115c9eb816483430b14969419383263ab400a8193032b09044f34193802a18ec3e9828f003e102c3148ed103424d2c6d380dd048a0b147704131a58e19b205fc05b006204c405f417b8f5a1ebc36893d6826304c4464828f15f104c600a824115ed02fe02d8031017e005452b80311d4a3ad205fcec7002a18744f2813080b7015c02d817b03262d9c0ca80be84471d4c3d7419584462b5c0ca83f30fd637cc2e18e091641088e6f4819591c62e3205fc05b017e05ec0c98b67032a238c6b341959b3a235c6b4419382f6064c4748b8a83272d9c0bdc015017f02fc58441798a32122c0a087530c7e22ec1ab80ef09ce206c91f8372817f064c02d80571bea02fc0bc819511c6235c0bd4195817e06540bc4215891618e473085230b6e185c111832327ae19b44d689aa832b06544648214832b37d45b741799bea19141998179032a23a40e3c8e3191d06563228df50666102c314895f0932065428581410ea622ec6698bdd01ae20b41df93d703b237b43d389470f4a24a4344919f038d05e61f786d7132a0304179828b045902fe6fa8179065e3bb415b88e311ae4e0428582631aee02fc2fd835d04990dce9eb87a6856f3bb40bc8df50c52504c9c0850b09be02fc1268da7237e273419e40bf8c3e0adc05f8e9686bb140c794432f9bea1914199863b1136187c0db81410ea622ec9f3837684c716b46bb419380b600c46fa81931802238c60641939bea064c9c0832e8327173c47488e31829055e2858f6c80b7015c02d815717120054120837316d5055e475815718fa13846f48241179a16cc299926b1961055e00a824111d60d7202dc0570062016c62988eb1a81016e02d80150c8a13a40ab829c80b719140fe8263003e016c154829d0c8a13a431092d7074a064c55d43a58c8a13a496b8621003e016c14e8aa503271e740c9871117ba061a131c64509d2264414e88eb11ca301413181570029098e69d85fb154e141c9d18f28843318e444c861d04c608621c6c6390a1a4d7a1acc80f096d0cf62d68358864f0644128c9a71d1d04de27a84a081f306446ef8e8e80af2cac018864500ae0c9c5728137166e08e459d88c901f104de46f88d316762cf454592ed051e316c2ed8b3304a22cd459681370a3e101c0c887b4864f015c59788eb11ae238c59b830716750ad619e81fe84ab08a412a40578062015a0ccc19120dd015e02b8ae51672236c4678b3b167a26440b7819916662cb44088b3481f33a9459e4061864e08aa020c2d1162900c60208061006207a4597403180c22cac07c80610062018407c838d00ae2cdc46f8b3b09d60ad21cad1eb27510e3607c806100820e3466d86450402277c900438d99c2234c66d40f98a6a03e40f4838c81f301841c68b2b072a00545988a37167a17f427e862703ca232459d8991119e094459c864901f2273c4948562872b295c78a438d80c2010459740e18b5603821c5c4fd1ddd01860308afe86f32d344678b5085372d444698b4a8123234c5e5407f969e23245a8406180fe010404881e900c22db429a88e516d501860f4853516d6018414d835c80c307a429a8b6b00c20d7646f8b6e8587237c5244091812201fc322853505860c8658788e516190b0e14d8b0d04eb31b4588409180fe09d429a82b507ce190c06a859d0eb20c841cd809105860052190c07f04ea14d421183e71d9d0b0e3e989dc856b0f9c21183a11d9d0a9e51f82a7145d024635c842303720242153c533146909d603f80410c8a08044ef853504072dbc46f8b6a832b32d446d8cb6823b0fd430e82b481e7168c2d58bda80ff01fc07981e5158d03ce020807f15a22dc40158de9039901fe020864500fe04744c881e9039a2a2c30e801505b64ec45b3867316e22d946f9851f08122d4c40780f30a26) (ReplayFast.packedGroup 6 0x90459f8b51168a10140c8880f130d07365708b01034b4dbc58341779e223a9404440e583be0732044c05b160605dc46b823f1606235c15b817702f203949a981a512561f4437983b3076e2df456f8b2901124e1459e40e59606235c15b817702f22b7c10a82050c0201e4312856b0c8a2df45c38b511652278428f892901ca273c324849b01122cf42b981fa859724e449e89290bb226f44e784970c9103960b480e513c10ade0bb802a85671d5c16c80f51e89078e1b08c1082ef05dc0bc902a82ef078c474817710b614d457a41e38a6a2baa0bbc53502ed05e60f781e305b6078c0bc80cf02e9078e0f781e31606235c58941e386da05e60bc81ef040505e615b81ef031605e40f1423b81ae13b20f1c1ef03c605dc11d82b311c610045bd86450b5213d43528191063a2d7a15fccff11be33ea15bc1ef00550ace0f78b02855f016c5a58b5b15b24dbc5c04095a41e06cc4698b4b012a2c8a155ca27167d0aa659a8ad717122dfc0e38b208483005c0188ae6825b18fc060850d0c2e4d9c0df86f70e2a006c09693ab0ebe065c18c83c7239908561798354809f090410a40238046013a07bc50b01ed020e30c8082853b1da430441b584062e4a092c12503690a2e1a7803c84d716841894259a702323212bc29d1a9106fe30b81be844f10041134255a1e600f2127c3ed067503be077838c847708ec01e40178636005a126c3f724f5092631f8f2e846308c468842418b4616ac6af42318b46343210acd650b5e3572092c7530a163b0c09282148037143400d4227881e102c670421d8a1636da061ccd30766030a10ac71d0f5905e69c0817883af0c147748a26839f0ee43778197087e1c8c15941c793c2366415741c3a1321bc20dfc1bb0a4e05aa0cfcde903f9016e18d805a82db17d40e1414b8de6003405c412789164b0205ec645161216ac55740b18a8e02e204dc5530295016e00b805b012e026c0b680b1024e00aa04dcdd5013647e40cd409b8daa104c17283ef048e22640eb409780b60c6c00b809b012e05b41738231049e062a04dc31b002e016c05e809b031d05b616d817504061084155409b8c8a375420986d503f205b40cd86c113b9016e18d801700b639c404d417b9c6a2e320bbcaf711c62baa04dc05b0136005405e831b002e05dc082802b1bd210240bd81990516235c5be8b2916c2053456f4199971e235c5b3417b95f2235c575417780b6026c00a80bd0636005c0cd82b703be264474d817b02ee09345b6417b9d3619142df8a8d056e20fc0d4819f01d206645ae417785d609620b3c079171d057e57785a315e1026e02d809b04820c6c00b8105017a19140b3802a8137016c18d8017013637d40cd8f55273d026e02d80bd0636005c3228df50336026c7aa8133100e062c1f382eb1d52057c610817b142205da0c5c18b038e2db20c5c8e911b62dba0afc2eb02bd05ee0bd88db17062e2c25c8b5c82f70aa45c6417782ee0bac10a875513220c7c3d781f9097629fa0bbc75507ce0bac7aa82151d5204cc0c58c211421059e210875503fe32f4176851902f5016e18d801700b6092208ec40f080e2d8202dc05b017a0c6c00b8645023a47e416d411d87e60e84209843d1cf103b6076853a809f013c5df822681d719bc77a40bd8636005c07580bd1baa047435586d90055047618d801701d602f46ea841f05b60aac10140bd817a2644075831b002e04743558105005504764c8824881e30e5434f40bd81d60c6c00b841f017a03c40f4811d002a059c35582ed00560fcc6f487eb08121bd42b785db0e2e07840df821c82cf07a413582da823b0c6c00b80bd01d6374c0f48f33023902f6075831b002e02f46f481e502ed02f6322820123f2191408280bd1d5900ae015816682ef00ac10186ab02cf2e7c4718b70829749442aa8344819b506c066817702ce052a05ec7eb07e619043d980ff083e06e410083a123f215bc5458255039e02f42ef831104ae3a143428e44839f1fac1db83c51dca2ab48258255039d0a96235917c817b0e741868a0304020f9c21988190fbe09541a0801d0179095e44788870b0e0a540d5825684c7505465f4257a502095a12ad01b205108760d59281043a0d1a11fc8e9173903ae18d801700b61aac01d40e9a57e03a45ce402589e6009205ec30d07ce0a94115405b863608fc00bc05b00ae00c405e80eb002e012432282391e2108b62d182bf00f103e65ad88d316c103ae05e8ea50c8a00c402b80bd00b6005c07582b1082e0e646c980f903de051c177813b045a098c5cb8add164e14cc999831516f508b62b5822d04aa098e46f8b0c84ab102c5c2832716bd03e6322801701d6364c158841707320e840fc80f90fe229fc0be834504f60bea07cc56b01f208b62d1825481f3102c07c88df16b60c9c5c040f9970a292411682b481d7098c73c40178ad6005c0cd89e71142264454682b7081603ac255819f17062d741ac80f8833f233c5c3881116c103ae15b856b13ce066c4c88a8d0c8a16fc52b82cb01d60c341cd825905e207e4503895925ae097c3e387a10f460584898918d011621a45c140eb8ad62a3431280eb033e109a165c2cb119e0cc452342cb96fa13f4525419f8ad62a342e485fd033e20345aa42b795ea233c57c40179d4a005a154cb9b170a20445af401785520f9c4ee84a71322)) (q (ReplayFast.packedGroup 6 0x28c133896d131619240f2815e82ab05d401d92ed012a05dc0508771158e00540618939127a24a44de89cf160a05e40d88b29163e2c84449862702d205520bcc4fd0c8a2c4c33a862701e1030e4b193a9018500ee04a803a82ef295c0bac0951e210476065920881a3189428185a90c91028604a80a101a2047406c80da82ab168c28f853d0c91036604a808101b24bb400a8a3f1496290452188930c4e168c28f81e514820c6c52a8a2f01ce06c41659444823b0284040864506de295c10040d1812a034406dc081147a235c52540d1812a034405080810c8a047497681751c1a4f4c3688a37146200545258a3508162c2444983db048a036c51d839f105216f4446411d812a036604084bc81a3020404a9437014219141b78a570e3a245429b821112561f1c3f387db044e034406c81fb236a2c2449c91bf03b2035c4d68dbe81b302042238a5e81a3020455088d71561028604a80810855025606880a1012a02043228367019f020432280cf03f903460508645012606d2050c177012a191405084eb02a902868fc817701aa1cdc2ce80951c32079414784170126020406c92ed0a960344145817902f6379c01781cb0fce514c379811d063606143128ac701422c54599811f8b4603c2050c2cd06a62c7c58e81690b4602841438fdb023e11f47ef4179946e0a9c52240d982ee035439b80951c320794049864502f205ec6368b5f16762b7406c8b2682f72b645918b3701b22d6a0bcc081058629120bbc175089e19140aac27501262c320a8c77f01ba102c12140f9880e064407c40db8366075a04ac093012a191427480db13be020410040db8c8a025404081fe812b47e40bb81550a96190c4f181e50126020404a86d704f200541468b3516ea2e240e38b7e812b05dc0aa854b0c86278c0f28093010215ac146828b151a189404a869f11ca273c92c8b8281b3101418283dd03624ea404f8245058a24e449f8a2b12de25ac2ea8895112e0684150826101ae036406d82250256081c0c6815082ef055422781758102396a0aac09313b903e62c585c90d49024e7528092818746d465d40938a6a02040c740898ffa070c73b40818102024c4f38089018605d44f2861d0029030e0bb80818112024c04080c301f2295c0aa4177812627720aac0151d3503e604980c30335024e0aa81770126016c14d409382aa024c0bb808902f20fb4976801503de07a40c980f908660fec209817b0d2250e4300818b288a24e48df81d901ae086207cc08902f20fb40c992290126005430e86f50f8e07bc976815502ee0e240bd80f9060a45145c088d3170d064e0448179012600540aa82e9025e08620c5c169160d05ee5d888d3176905e60aa81771d5905560448093002a05dc52b8f10812705dc040809302a904761548b74812705dc04480810c8a05e40f492ed04d208e45788b7f171e2d1c5ac81b3023a224c18281ef15ae46d41ee8939131a0854590824501262cd20bcc1770102387a0bbc089051e05d60408b0881873a94044c0810c8a02240618257066605d446b88e91afa03bc0ba88d70186022404088e9002a35f20bac0890186191412b833301020dfc0bc80ef8c3a2264761848b01de0b1a092c7230e221e92061c08902ea04944748089010205ec0618b8a824b02040bd812502ed05ee044818a82f302040bb408981120b6c0bd8179269200520bdc081011205ec4758b8882f702045b3413d827a23ac15f41798112080a0bbc01516cd02260448177002a0814015417781020664044c85b270205ec040c08902ee279c0bb808103260ba42098399045a234c5a8822d0102064c0f482e9082605dc0448179047e234c56f8ead07da4bf4219838901f2073457c422d8102064c20982e9073202245a58179011202040c981e905d205dc116823fa5da3ab2116cad9045a4bf4756422d97022bcc9b780f88327022416d8177a3f2020209ec30919f502565ca813d17010206044819313ce064c00b808901020a6a048c091178d02060c98c0702ee08fc97683ed032602240bc808108220e7c97e81e905de2b6400b8b37173208b45c08af3128a02543e3814e810305dc11f92ed02f202240c98ad902ee03e45c081e9010108fe0448ead0327005c044819304a2064c11f88e5161d08fe0448177032608fc0bc828d172a04f46d68b80847f064c04489dc83270ac400b8089032608fc128cb4b11ca2d3211fc19302ee02240bc89dd03d20a342538285045e4dbc6d68b828327005c0c98b3f032605dc11f92ed00ae101400b8241168a06442d18250847f064c00b8089034b2d2c46f8b4e8327064c0bb808902f208fc97681a5159e18043128b5b16ae168c8da894512521f1c4e792030c92187427d8b54834b2b1c0d28ae0847f02240efcb0d11be2c420c9c1e902ef022416d808902ea05e40bb81df11d62b44597926b2692064a0efc177011205e411f8ad902ea0b6c15881df1d064054018851d14ba2cdc5ad8075164626045bb41df83be0abc57941df80621674211880717020aec0ef423f81122daa0a6cd0519e6053465441fb8b4625120efc53f236905de0448202820b15ac5468105119e2b7c4a28b86820b2b6c4a28b82811304140448ea5007504160448177020a005a0bbc089012605da0e6d36f02162e1a0bbc179011205dc0f482691d4a4bb456381cd00ae) (q (ReplayFast.packedGroup 6 0x23644628d5480ff01fc46688d11aa501fe6ad88e71b1d01e631985f680b7232c46e8d1a80af34744688d18809f0b241ff8c0b1b4101263dd852e807703740e24031802a2c2a015c48b271d00960778218803f06f4080401985aa29141678b22802f18fc28681bf002e006c0e793aa802f06fc00d823c802b007c00a82db23f2009400b8015003200c40674025803e077a00bc01f002e005400c8079017d007e02d802511ae024c00c8b50802f005400c80810c8a074400b802b07ea095c00f819f01bd007e00c80170056005426a864504ae0fd46f4801e8057020404b8017002a006409e802b03a2033a015c321002f016c00b801905ba009600c80151681007e04089ee802f016c00b885b003e005c00a80190102009458486d710ba112c02b8737011632b44718c9e804b007c28180190056006401288e3169d009600f80250efe46fc4e6801527ba0342012c56b003e005c00c80250686015c01d804911c6343411882b48093005400c941302ce33e201dc01f0032005c012834300ae1dfc8df89cd0e42185c01d8a0112e900ee00a801919fe17fc06840258ad6005c00c802500ae04cc3aa937125a21ff4403881b0bb6179c9eb80890da608848e3803b11c608c407c8cf48077005400c85a901f233ba012c01f0efe46fc4e680d1003e1dfc4a680dd002e06cc00a80190b9a17fc67f8cad0116038c39b92db19e9007e02d8017002a00640408a8f11c6216c54b40178032020401d8cc3002e007c6f0835f06c61c7c0d78b090bb617e430c937100ae012402793b30e9a218435987a90f4e0b0427980251e51013e00c809501c20cd2024c0190076005c1af85db26e2015c20586190bf2020400f8b090e3e0d8c6618049017a05bc9d9804f0e9a064443086a50d6613cc3d34017a3f2005c00c805700fe1dfc4a3892900760054048879d275202541b78bc111d22f2204ac0150032166a048c0150032327c4748caa81170b140a8407f802e0122027c01501022a744748a9a8093005400c8081151e23a454a403b8102005400c809703c5005604080970029009607983d7009d005600a80190536022c00a802500320a6a012d1f900fe0a3c02492ed0076009400a801900622ff45fc8bed17f6141c08f844f174501e606a87650061009600a8019010218a4024807900fe00940d786d70122168c1c585fb1e52192402b89cd05c646fc97e82aa81230244024807f25da211c00a801904e6234c6874091804a022e024926b00fd009600c808b23f20064012808b9182005400c8b4a804b012422780790032015c3bf894712520054012801901224ea465488d3195d009603c801900ae1dfc4a38929009201fc9768015051e0ac40128ca527522f12012c0250a0e2f1c9a4814c804b015c3bf91bf139a18a404593490049022e5db8ca30b461a7a03fc0150032094203cc049002a00640408a9311a62a6403f802b003202044698a9911ca2a5403c926b14f101fe04080190092005454988d3089e2a6203cc0810032234c54c88e5152a294429993491521012600a8019034900ae8fc8056802b016c03c8ea50092295c00c807f25da00ec5738015168609045a2802b168e13f436c81e50b462c5c0788acc80ff3a9400c837880f3016c752804914ae006401d801516a22d0c5a388cf081e13f42fe8b4d25da2d142d18f290d4a015c0c882eb25fa2cfa024c05b1d4a006403f403b8032020451c4025858a03743ce89b11785006600c80950091006604a801902ea009401d80e50db2055201dc02502ea025401d836f25ae005437980db01ca00ac9c9808b11ae2df403c8b8681172d8c5b28079814604da01dc177004b05d400c8095049e295c0568389002a00ac01d92ed073e0954050802516522c6458e8b21163e042c27e85a315c619240f289cf159224a40614025814205d41f68019015a093c01d8a5725da09541cf8095002a00ac040838905d60094310895927a607945848eab193621fc279808b139e19240af85a300f2042c5ab408b89e61f1c057801516120f6c4bf808b02c2097c0d684d70199022e045832d060a2d5a012c095002a00ac17580810c8a07e40128ac70cea03c2050c01902ea093c01d839f14ae00541c480950102292c51d80d91486042c518402b8c4a189c5c740198102028436b80950032235c01583630e3e0d7c3e392d70c322b7c0fd8b868033020405086d7003200ac1b1871f06be1f1c96b861915a207ec5b241678b463ca2050c09502ce235c0508b3c823f189408f41678142006459740a18032025405081559636235c59440a182f205540508095058a09140bd88d700564e4c1b792d714b600545be86f31612059c27e80a30c4a14ac851417b848a028416283db02f2055400c809500564e4c1b792d71a5a00545b186f32762504427e80a30a9d00ae00c8095005505e600c817781024ae20aac09500320392082c21d1cf900660408175020a006419b8e0d06c61b5c3e38acb03f62cca00cc10502ea02540bb80a102aa4b5c379801925da2c5459e8b311666028c31381368033041404a8018820b05d41f68095063602040bc82f1066e38341b186d7049a1f1c1df824b0866041499187db10fe26a20bcc17502ee028401d92ed02aa4b5c379801504aa2c2458284fd02f22c7c2d18f2903ca2b8a0bcc4fd0c4a0f6c16282450f3a) (ReplayFast.packedGroup 6 0x18b4809821902262c4457e8afb02322b1a08dc19102362d7c5968955163108660ea894712522c442448ac68137084400f803d006214543088a5705e20864506809b175a30744fe8c4a840319bc065883c839308740e480d7007a00c428a81ed14ae0bc417a81f30c664eac4e48797069a032c4868be902fe2314100421d806207b47528bea839300c40f9801f007a00c428a81ed0c22295c17882eb1d4a08d421881c901e20864506809b17c507260e48bde843300f401881ed05e20bac17a82148393145431993ab0e6e2f845f48ba117d610340e44203835219bc96684be81d70f9c01e80310a2a07b430882f105d6104418680eb02da24642644181a4a2335c29091f4803f10c4101831b007a00c428a81ed0c220bac17a8219043a03c4559932903e618cc11a834d141a06043cb836b00d6007c2e08553064a397a10ec219007a00c428a861105e20bd40f9863327561e5c0724219807a00c4178820303da295c17582f503e6122c3088235063614544778735030a0c9410a891127161e5c62c42159d76391a108c1f30061080e01e8203040f295c5884203840608161758afc840700c4101803d02fe2c24102895503e62b1a102c6cf0061080e1788afa840307b40788a5705e20bac0f989110e6e323c5d98c2918762f9c30680ac81e30bc417582f501e107fe06c803083fb1aec48e41838f72060a062c0c5192107ee3e391c300b507e616f920c82df4a2c0b740618736018206dc2c501b5070645881c0820b0dbc08241778c7205da0f8c5130565033637180cc8073014c01c41ef90ce0332090c12106b5061e0d2818682b716340ad40c18776030207cc0f90061011e0238030827304e401841e9814e2c0a040c0810061079686a90db0f0243620f1c2f900520bfa0efc24707d2104c1e841ad87ce098c34386db0f4225dc08f404180ea0102057c0af0b3206b42cc87750f02444a086c01916d50246048810d2815075e35a81d1812e1172084ca7702123a647e941cf8d861adc09940498e8a025c2a48048839b1704049413d827a48fc43841a7801e004c0f581a683971a3c94b41c9858a0a7a08cc2c50231049e3198126838f1c649eb805325c907160e28ac3157e234455441c5838a2b044658aa6838b231446e8aaa821b045c0888ff4821304340848f4082f705ec9cb8f8b08d644620e0c48b0d06005c33381c08387151c50c4005891614243198765000a0dac27680fd0f31037e39080de820b46ac28a871d18b2245430986330209039628480ed1152039448841c1990618d444d855112b207da0d0c5dd06a104f609e81a12072120c81d41a188fa11dc821413182f200f40d0871d02621e9a0dfca5718dd04c636886d3034224546ed87db076e04c20d0c1a1122a00f20d0c7db0fce26b20c9ce5900610556256943a825b22447094061861a104403040ab87ce0c3a02ac05513ae064a04ac155015602540968fa880b7016c0d08c8e837b199433f41b58d0a1eb20d6d10d0ede443a0d2c61300610686450805b18ee1f3c624419f83ea00c203cc611091601e20cdc4190391066635a938c808b226402241938d52271a0c7ca45031e2a9c46a8ac0831f291447388cd155505ee88d912708ca3e3a0bcc50b007905de38c8f3d27ad05d64668a4482df1c8c6274029805200f20b3c6330b7231ea0afc185075640d20a9c15316de23645b6415391ce23845cd414795e62bac4738af4825b02ac2348fbc8157055404a847f08ce3eaa04ac48309020a92022c89b00fd00a60188611092a07c40a3812f02760bcc17282ef04a6040c4e489110c66482c04a86f705c21aec022897b04e209f41408715032e014c0af86ef025a02ac1e3891d02a60ea401487e5188900a67018de31d6600a4728415f808a065c4bd848b0c6618440af83c11bce194c4f885c082bf1aec029861101722ef494585290f8614b41e892a7083a0d1c32983a3110e17020aac30b27fe1214237917482a710745378f0d1bb905461a3830d075105162aa8152826704cc25a81450acd053622c85c0827b3d747b084751ec504de19f8953075104ce25a813308ee117c7d541339f3e11ac8a6411f8cc21fea085c03d0c2227ca07cc6130e090206040803c81e707ac01840eb88220e7c1f3830d0c8e03ac98a40f183e63aea077c48b0a1218cc4e4804509d903b628486111b060d32072c0cb121a2722071c6611b49007e0dc801e81c318447b640db881603741218da0819f06ec06780ed01b615c206fc5150f61036e00686f3036e06e40078051019a388c47a40d98d0600f2068c5090079033e1748455055a49d417582e905c606e458682c1036e035c5198ac715c22bec5898505013e2402066c0510ce2030e1e583b9001a1bcc144870281830f2400e833e817f0fa41788dd8803706fc00d8140817b1a2434787b0815f0e5c2cc877d0f1e46a2056c0dd08164e7466581a0802b00545c8408b87c20702040c5b90d0501fe045808100fd00f600a803c814723845ad40a18142108400540a19af24dca04bc4dd0afd0256060834c81270ae413580930ea211dc8b040938906507a048cf7d21aa044c7f2405b80b631e43e58c4080b71f243e68c4a80af016c02b408b8116024447088cb1b1902466a888c71ab1022e6c58d9111aa355a044c089118a2344632408999262374633408191ba)))) (q (q (ReplayFast.packedGroup 6 0x233446c8b1311622922005c0150016022c1ba40158016022c5b588d100da2e52005c03d09160054319808b0c222c4c03a8c830132002c32d83b30ebe47bc0b7814e813300f400a8b13011601d4056889b190601e428482170b42070401788070af6056c04c80d5025502b628486111226086c11989f48117005401e8683002a192c09c8af3002a00f40fa8a4503e6037459180ad081e22d40458b8915b2184407286f3019a2e5c4aa89fd00422cdc49c89430b76104c8df8a23170229b47a78a270c0a035c0c68b5b169627241cf89511749033600a81f3027200f40fa80dd0116184457980e50a12122c5c4889900da01341f68711172a17042a9855126821fdc90583c707822d2c0658201023a08bc06681cf16b61afc1c340ad802a07b400a81f315b22c4c4588b970c1a02b2045c01503e62b640458b1311622e5c30680fa811700540f98ad9007a22d40fa813901b229140878af302c22c8c0458939237e30b42ad8b3701ae272448885090d06115c3ae88ef0b7206140c3802081b303645c0812d116a00540f98ad90c0e00f430881f5148a04e457980dd0c5e103c59180fd273a2cdc49c91bf144a156c06b89c912221a0c22b875d0e6e16e445c8b950042214444c804d030e3cc43a08b4b02d238ba09cc1ed002904b600a81f315b2181c58980fb83da02b600a92750e6e07d452281f315b22bcc06e8b23015a1a4a06cc0150b6a036203acb9716d622d401788dd1729010603a8041165d035631a889b0c2206e424585f701aa16742bd84e50f7e18d4308850901f6092421185c12772041c0e188c30265037608788b501b9043e01e81af2619008658980a5004223145cb40238652008a06ec02f007a06bc5878b0d11b22c42069c00d0f0e1e14749402f962600bc01880a3a3f200d204ccb5b15e62e2425c8b80806b00f401a81f504b24d2434a404f8a2e184409d812f069a1bdc351872c806b18d401e8611113600d40d78dcd0d06142410481f7082e1db41f48de710f61bdc219809905822c345198b11158e2bf45708505124500d601e8035082e07cc93a86350c2202046f385090dee3aec06589a2806b0204584803d0d9600d458c8ae31636299c1bd8b1702722c9c4708259164500d60408b09007a1b2c01a8ae5165e28dc5968cd5165604e459d88e104b22cda01ac08116121b2c0d48635007a043c01a82fd0302059c32d920d10420ecc1fd909f009e2d4c5758b6b032214142849052809f09141ea80d3009e028c4708af281470644051404f87aa38e44708b5b15e6288406e812d009d034e5af8af7032206cc31680dd009e38f406981da830328f4522806d11c229220b3c73701b62bac579806d0329043e12c803c805f2c4c018803d021e329c29a8643084606e4040889b0c221b2c0f38de70a1201e40f5800b0d061c9c01786f710ee07b445f80c7065650940b3815d1b662c3413781e903c9059e14e8a451e462daa093c4e5070a04aa087c0310846002c01e81eb01aa184404081e71bce142407286f7005e1a3c065811d121a04ca078c633027604bc078410d8d06122c3198517113218441a68f6d23de164405d83b90aa2472207ec10f2739037e28486330c22049c1d68f3f0eae0bac11a80fd019e03b43d783770e32163c0eb40a78c22142431987212732037c1a68f6d0e9e1a24063844d1bca1b6a04fcad1013e28f2050c3b3277501b609c8aff007a00c471f806d02622c340538b0303c602840c040a7807a00c40d7813100da067c61192ed03da22c40f982fb160e2b845898ac7236a103c3178939237e18cc284848b0ec608ec0ec406d806201b41c4813915fe029c976804d25fa07cc58387c716024bcc56340a7827204c45868b03035a0e8a036c03d027206bc0988b0d15f601b428b81f503d6059c58182d1035a2c2457080a7160206a40c8904e80db00f471f81af027204c45198b0d15f60b4c0868b0303922b840f38ac7036201b470c8180839304345818139007a06bc57d8131161a28cc1698e3f036601b40d6c6cb03032354589406d95fe029c5808e8900da235457e80a11625043601e81af15f604e457f8131161a0fb497e81ed116210cc5808ae11626104c4b88afc8033043400c8a3d05a62c6a0bfc17f007a374c39f8b0c82ff4e5458140c598be318c3e48c64811302240628c6282db25ec32a8f6c81f33ebc22f8fb8816b02d407c411f80c61d1c32b411b807a046603c803081a3034401840eb8ca200c2074cfc5232e11ac8c240c98b76471204dc0e91015007e17a801f146501862248132803f072400f80dd0409007e10881c9007a295c17882eb0582007c588889101922bf457d8ac7160209144fe81d31271007e04d801f15fe0bd4018803d0a2a18443188653010a10c421788ef02fe084452b82f105d60c34151811f02aa06b403084e30265026e01e8a5705ea2c2410881c9003e00c428a81ed05e20bac04d841102320c341f3839b02da03ac101818104020a8c05583410aba47d2075c21105e20bac17a806101960bac030822b046e17841cd83e7082200c401e82f101d60c3428a861102da1324186870d0e32018c9f18cbe82332d3c5958acd12aa2c5a078c51527561e5c1a6409b839200f452b8b090c5a0844018851503da184417882eb023607544a3843112520464078809b046904660d48b090236) (q (ReplayFast.packedGroup 6 0x3dc47b280c90aa6151c06587451f9617dc7ad804b09b6253c02a8fc8814f029c241848503ce03448c741e78906001c01e80eb1dfe079c2bc811883cf001c01e80eb1dfe07960f185470231078e0b68119007e113433286611cfe14ba053c4830d8e029c075915882bf0eac33c815f206611a4818406580ca3d820b3c1671f62120c8bd41db88e211a47b041d987563c341d441d782da00f20eac0c900c64c920e8c0cb0129045633c83ab009d03e603581d0805b03e401680f9022a3e7422f8fa8822f1ac40ca411581f211ac23b914a81cb291447080e48223075408a900502223ee208ac117022a3d2a0eacff32202044c7c440fda7b24ef2018c0fd00610386070803083a747cc018411f823e00c206fc0df0061073610a8030839307ec01840d581aa00c2002c005006107060e08030820b041401841bf99ae00c20d3c1a7006106860d0803083774a7c01840ed81da00c20d9cc71006106c663d8030835b3974018419b921600c20cac36b006106464e48030831b23bc0184187842e00c2026c04d00610616a28803083032444018416f921200c20b6c34d006105a64bb803082c746ac0184153a43600c209ac8b1006104363188030821716d401840f58b7600c2077c5b90061032e31980308193183c01840bb8c6a00c2057c6370061028e0f6803081431444018409b8a1200c204ac653006101e6326803080c718440184017802e002a01cc031007a1da434a80cb0e461c440318b12806b192c0184017806200f43088017122202ec28b802502464bac1b5806b0a76067c05787690d0600c401e848b0c66184404d80350b7201142bf4035806200f42208013004a11749f685c100f201b434b80e2802f00c400b803d0ed207d40868694802f00c401e8517004a005c379800d0c221bdc97580390176052427280950152067c0f586330ed2026c22080350b72011403c8529032e1a8201ac0310de6003401e85c1006a4c7c6f5807900da1a5c8ef409b8062032402280b0807300c401c8129139100e635d8038802f04d4018803d0176130407a80250de6003428b87690266139435d84e303ea005c1078b13013616e44a880a1213e0dd204dc031026600f42458611008a01e49c5816312a205a40cd809a802f00c401e80bb098203d4012851703ea07ac379800d091618443b480ef1136028c9c581cd002e054a07ac0310a2e04d404940bb817600f43b480310a2e184424580f5122205b494f40bb806200f428b86110ed205bc08586dd005e16ec45a805d1eda0d3405d933e821700c4319810a82df00c401e8683007a1da4018836b1222310c2dc86dc816302c48e2416982d205bc7dd84751f8d05be23e8477233105a68b58fa50906457a0b3c46908e23eea0b1c0310c6606f43df8e451db220ea02dc8990e6a226c02d809b1e75056e905803082a31fe40c1414f890a11fc7c1413b9f0e43ec2409104805b120423384731f3100262f58009005904e62118046825f01ac099412d804a144c111412b9136190c2fb40dd83ce00c206dc0db01b903f6308896081e303c487140fb87663f3207cc0f922aa3e6c237914881f303e423d846522e503e67d384611f65037606e915881cb29140728abe81e33e0c23290ee81cb239c5b740dda2ee11947db40db81b6117c2358fa081b7453c23b8fac81b305441d540659ec611a47af404f80ca013c23b84751f25019688d8f8f08fa44ca027cf8b0906447a014cfbf08d645fa012c19f005200f406c8065004900a6036802f033e00f406c8374804b00c401e8b13025e00bc0ff8029028247e402780250382170206cc0f1006103363418030819723544668b6c813f027c8bc8fb908ca4572056c1bd00ed029e0539163090a45a2053c47d08f64682052d3ad2609027e04f915308d63e8a04fc47701f102660fc88568117027c58d4015806200f40f986330a12005443b81f5014a07b4045821513922444486800f01963972045c03d03e6037c0058015005e01b44638b10802b07cc01e861103ea07b4052809901ca00545c58af515b6291c592808b173603744aa80db004247e459c408b802a00f40fa81f3014a184404c80e50d062264066808b1671005601e81f503e60294308809901ca07b434180d9002a01340df88b10aa6029c077401581b200f40fa81f3014a184404c80e503da2c2406e80db0016008446c801524ea1cdc05640db8a1218cc06d40dd8a1219a433080e3135a007c72a891081b7007c9eb80750ddd036601e81f323f2037c06bcb13119a002a066c4130de618cc245804d0e22154493c83cb001a033c3b18162811707b40f9803d009a06fc0458553014f3aec9054099813202940f681f503e6029c58988b124ea2c2475287370016005405688d915ea2ce406d8b24815b2bdc59d80db164d029e01e80ad119a231400581bf1612292457b8add16762c9c0538b84815b2e2c57a8adb148e2ce45c18b25014f18ac30380fc814b00f406e801f014d026601e81ed03ea07cc8fc80df1626043c00580a5007a1a0c02689770e2202644e489110d7649e42e04099807a013444c86830c66122c04c81bb0aa2170204cc04d113200f4341863303e61844245809924163aec0678079251615442974099807a01349f4868281170a4c01e88b101de25da03ad41718b1005600a8a47005e01b44638a48802b) (ReplayFast.packedGroup 6 0x54589806d01332c444658b0280634714018408380da015203fc06503b6120c81f4023803608a400d82b10065006e00080090036008c0d5807e80df059c8cc8fc708d6461a011c03500f2006c01180011266002407785850afa161c0378099010624140a280ad0146013497891c8815b241444c81f707524fdc0dc81dd021202e40e980e702bd02662c380ef00124cd42ce933d03ee0ea41de83b3030a055434e408380120004499802300f203bc2c3806f0036020c97881ac811b007c2eb4083814607740e283a927ee0422037c44918fe4bc4051859d0111015e25793fc80370024000803f089a199495093250962075400d858702e2002400084ad004607542f29325096200fc226866109c64cdc3648193003603bc03780570b0206dc0618c5903ee007c087405787920f0c1dd8347074e0c9402b80830866007c0104083874e4fdc7898eb880df07740dd401b80124cdc01a803f089a19949509325096217940ea84ad035217040dc812b01464e4414a83c90776006c443402380020024011806f01064c9425881230375020e07992f100ff06b4224406f80120004011806f004a03bc2be81a300fe00fc0cf807900a200f4015816d113a05dc022407f9e3e112405981ac80df069c22481ad02460642011c585123a07f464286610302113400989928003000401280230266161448e82bd002d00ce00485c08047008c01e402791320222011c063260e00cc5064001a4ca04cc2c281fd000200f40ee8180803704dc1d14001801204cc48d92a10b0a24743308951004e01bc0fe801b0b8206a433792cd0e1222041a5821f027a01e401e80cb0916283408c81430526016473a8dbd00023bec78386770045016602c8dc508ea36d202cc48308ee3b2200dc0090266246c9508585123a19841c2802700de170496688870d5e046a004c00902160052004c0eb003603d403f86dd011a0eac00481f714fe020c34580590a4249f2041c01b01ea02341d5800903ee0fc40be83a9061a264403f86dd006a0d1c3fc811f0111002607a808d075201fc08580090dc2310c5a4400981ea02341d58991075201fc36e803501d6020c00d80850132047c8dc86850d0e000c04f88a301b202b400440d981e202b60bf8a748133026407580830036021407a808d0752106c1d5899100fe1b7408580ad038a3c340bf81dd07261e6c07b409981ea02341d4841b00fe00d41b881e101fe50ca046c07f01d6020c00d808501ea042c0468951039e05ec98286db013e2ad4342885f125a000a046c0f500fe1b7401a80eb0106006c042810b011a05ec33c93f7061a03640fb841b013248f4056807726e246e47188c3301e1036607a86dd01d629fc662817d07e24c1419f86b100b214843d6409981ea020c00d808501d602340bd867927ee0c3403f86dd006a042c20d923d015a01dc9b891b91c6230cc004408d81ea01fc36e810b0d6a1b6c3328ab512ba022203fc0eb0106006c04280f5021604cc08a8991011a013c9fb830d01320ecc20e841b03ee29fc0be8f19067e148403f4099861a25449a78ba4811b03ac07a801b0106023404281151322022203fc27b0f6201fa046c0f5075203ac00d8085010604540998035021647e420e865725f227d43ac8151024e07dc0db8a7f02fa0fc406c809904260232041c10b002a020a047c547019217dc455808e8123007c3d7408381d6151c2a9801b010a03d4064803d01b622644c880830326245437a83ab0cf212bc18083b90bee024405d818e81b700f406d81b70a8e03d4064816b0111038617b85d681b700f400d80f50112041c0fb409981760262053ca7314d6237453a405d9f1e3e342348f92803700f406d803d00360324975401b807a036c05080f50246042c0128035007a006c05380168037028436e81f100364e8402e80e081ef002407840db814203dc06d801681ef10fc07a86db269a045a06dc025006a029e2eb87af0de6003407b4037834a29c2014c5c10706311405281930392096c57d40098012117c23b8f8080133dfc23590e0800f23445894003814e000c06880db000e497499f803f02d9001e00480d103ae11ac237918f0006036c2a38eff000e046a004c00903ae000c06880db22ee1204014855301ea000c8c480d101b6029c0eb9177090200a47738689000e00d40c981c31ffa044c01b90f5143644b421881c502061b7201bd1771ffa044c160879124fa2912004c00301a2036c0538689004a07fc2a980f5001245dc8c490f503261e4401a819f006e44b400580890207047c1d44009814e07fc00180d101b6154c5058103019214c40eb800708d63bfc8ce80350386002400087ff243d00de42f80368013002482241c3807e287499f81c32721075e0688fb7007a000c06d80a71f5a119c0148dc9000e075c01f933f038600d49c840a781a2000c0538fad1f6e11a47e140a7814e120c2359182814f464c2389176813b28f40b48a4880ab005434a4003800610d401e804b80c6026c7b64003800e000c025803d019a026c070848b0196018c72f857f03c5012e78d8ecd0d12163a001c0a71f42000c7df847f01a23eda001cdc90d8e001c025810b0b0603bc00180551b5e3f2c075807910963edc798878b1f921e9c5d5809c80ab012c2bc8dc9000e0462025cdc9000e07944a88f7b1b92001c90f8087190a))) (q (ReplayFast.packedGroup 6 0x4099804f05c2160c01ac3a908360762018c029003a211c00f80310d6a1b6c01b80888063005c0428029003a001c423801f02f205ec04e83aa803b00740988b0e803b002400f80af007a007404480298a6a002200fc0a30013005c0bc80cb001200f4031848b0e42382c0ab88a90286007c00b808d03ed007e3a780cb003a4d62004c017006a00a40bc80090e9e007c61982f70062127c0cc87ab07262acc50e80f68063005c01a8009003e0bdc619874f0cd200a4065817900c60ddc0b286b50066012200fc74f0cd205e400f80910f5a127c0bb80308013005c0bc803b003e00f40668075001201043a4804300a619b408c85290029010e03181790e3202f40ab4041802e08440658179039a4eaa01dc017006a032c0bc8cf1005e002401e803b05ee01d40218041161d010e2458063006a00a40658179018a010c264811125164f5a021c017006a353c0444041806a01c201dc017014d00d600b8105007900a600b8084804b005c12e4023802e07da00cc16f0079005e00b81ff005e0284019819f008e006401481ff005e010436e80a1004a1ad427281b5004500a60ff804700f2067c01780410dba00cc00480a1004a010c01a86e10d6a160c01193050d0a1a2c53880891ce2383c99e809f03120ea407d8ceb005100d60ff8047033e00bc01980170142006600c817b07520eac114809c802f00f400b81ff009a00d406580a1004a1ebc05e87b10076052a026c1ff005e226c0cf8026806b07fc004941d24ba05b4a0e8025267e003c02881ff00f2067c026925d095a083401785c1021a1e4c02b81c70d6a00d2026c1ff005e1b7201ac0a1031a00943d68685006a497438e870d1e72022201ac02501421eb4379800d0d0a00640ff804700b600d4026817b01520654a1091b11c6e0a5c39985ed00ee0ea41d5859f061a0da4490405b824601360c0803c808f02840ff802f0082011c0d28a7100ca1b6c33486b10531011e0cf81ff005e00f4044801702520502020c19f002e07fc01780a1004a1ec401e871d025a022201dc0ab135900e602f812e8033021c00c805d0149006600b8039033e01740448229033e02049fb40078076005c01d8019000e08a442a8869108e002c01e88d90dba011c622869504ca074c0d78041024a0bf48884047826a2c4201dc019000e043401e8f4302dd001e58980d7118a001c103803c800f231400c80d702f206340038b6f0073066c01e4019809a002c00c88cd1625006600a8019009a00e41c788e716b500e600c8847188a016c0238421132204e40268017028e2d9c5b28b2f16a600ec79540198032005420e804d00b606cc00b81f68033013400c813900a900660dc80150176195c97c8835083a226c026886b10d2211c02d8153036603cc5848073072200f400c800b01162b4401c815903262d9493c827f0dda0bf42a886dd220901ce00a804d1696239c5a0405b80aa013603f80ad009a211c00a8088809b02cc0b4804d026a01cc507805a8167211c01e81791bea1c7448a8c450166061c09f85c081671ee40bc9075141e1e9a056c847015a005401e8df50cf102b600a88471176022204ec02f007a023c6fa808880e71b9c039408f805e1a840054087801207fa035c425148e2364466809d14922c4c391886280d34fdc1d4801a80cb07fc019c02f0065016e0bc80908093021c09d402d802607da011c02f0db50076017816e802700f40518211033e0074009802300be048487f87630159008e00984e5003a130409986b10f2600b4017936880270074260848b00c6028c108819f019606540a180df019e008c96781210026012402d86850b1e1d1407c81a080b7018c00e84c1032a084405180cb0916067c0a180df019e008c09092cf002601249998093005e03e444c80208093038c35a8899009a01240494023882601ac13b8283242202b200ec48b014608440cf80cb009603b401f80b30286028c0cf821101da012c01f80b321fe01a4033805f09ca0074047804b019a00bc99580230d624d62011c0cd0be202340879335002a00bc0b4818d004610c4032401d8096032c2f783c911360f0c1e6889f003a082c05f84310ece0df406686b9005e4cac004859f0182016a047c19f042203b4025803f0166032c08c803f0422067c0d0802f011e17042bd81c3011a113499a92ca8167033c280857103be057408c40ad8826028c0cf83e9018e4a1478483170ae1025606480090129021e0a78f85090643e2039c68d0305019609984ad00ca01cc9f9834480e7006c39a808700e613ba055c02f0a5214942e040a58b8207fa04fd2f9267a0ea4a14407f817601743a988bb19c60d2403f866b007a018c24592950329026604f933f010f03a4043847108d23ee2043cfaf090645e2041c02f014a37d407e407f837a338c6104073803621a442f80e880db02d40e9405d807a00bc06640318916032c0398194805f01740988031013200ba02ec0ef0105010e0128148806303bc00a4023a4a6008c069800a8047082c08c401b80ba006c89384832255006e238846b22650006000893300da1614004801b03460674018802300c900c604381450d3a010c0b980b70061008e000806d003603bc011800902c212b45898b0f00fe2b1c0c588d115fe02ac581407f920a0844044406580ca01fc820846b208501b600485c10046) (q (ReplayFast.packedGroup 5 0x1c141800c801700dc00981bb24660164018400782b6122c031938b0afe001401c8133018e006a000c001039647142608011001e0054003800a802b226c010400b8d1e00ac2bd8529005a0082000c48b00c622643948723000a072c8e284c1120a0044007800700564e2c2bf857b0a520654722802d0082028c0004007837200a4012800700290016245806302b6005c01d8031000a002a00bc15b0916018c01a81b7016e00e49c5400383fe01e40018087002e00f4245804b003206449c5803f004e4fc200bc05d11362264010400380ba000c2f783cf003d000e0ff8079010e017400e8003007a122c0258019006a00fc1488016800701e40db80dd008e025c0178033008a000c030401d803a01748fc87b3008e008c0b48020808f084496b8088803b07fc02e857d0b0a019c00e801f807a018c00f8019002600da016c1971755005e00b802c80030004047404580021b72021c00100a9002e000800a804300040104041802e073201dc017023900162828004806f0004022403581963c2a019c017156500be00b807a8057032c05c402985ae001200ec01703dd006e00b807c802b005c0804005807a03340008017002a109401a80331136006c00a84250216001200dc09b0916018c0dc801b113600a400e938a8053000400b801b005e005421280090382039200ec001005500160128003802e002404d848b00c600742bf938b0a520014014807b000643fa00dc001002e00bc00a8425031d005600d80371626005400080cb002e291499a805d105a01aa01bc017147900d6017818e8037005c02e8a47002e00040ba40078196005c108848b00c63c2c2b880cf023215fc29481951c8a006c22180c7023a001a018c133012600c477d8ef90afd00c6018857f1b7611f475f40319b7a11f4760402b805e0352014c09b0491009e017814c803f018c015401d80c605aa00dc09b0ded006604d88a8801300bc2e040038136032c00785290be217bc017857b035a001ca0e932d016201bc04c80030326228c4248b9a800f00bc245809b037e04cc0bb86dc8003005c0008e71000e00bc01e81050112084406f400781960062000c01f005200744238009015e05e400081b101110006014801d108e05e400480af012a007c018800124ba020c48a80888003005c0bc8033010a00a400e8007108e007c000802700d2006c1d58035107201b40444035802e0024042801d108e05e400f80690d4e001c00d80af0b3e00d42f6826d1c6d009e00b8179001202bc04a8031006600a400e8847003e06e42bc8089004e06940b18c7f01720382018c0170066021400e8007108e007c00481790062) (ReplayFast.packedGroup 1 0x1a2021c0008003034a00240e84003808600060ff80eb03fe021c02e8003007a011424580630de600040ad800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39008 : (runProg 6 (evenMask 217) (s39008,get4 s39008 0) p39008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h36 h64 h76 h80 h84 h103
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4057 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4058 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4059 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4060 u12 12) u20 20) u76 76) u84 84)
  have good : Claims4 f s39008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2996,Z7011,(R u1 Z3 1)⟩,⟨(R u80 (R Z829 u76 76) 80),Z3825,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1556 29),Z5262,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z6122,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3094,Z7505,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1136,Z4806,Z1136,Z1136⟩,⟨(R u36 Z1836 36),(R (R Z5407 u20 20) u84 84),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,Z3335,Z7664,Z347⟩,⟨(R Z1253 u84 84),(R (R (R (R Z4940 u12 12) u20 20) u76 76) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u36 Z2047 36),Z5607,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2754,Z6614,Z2754,Z2754⟩⟩,⟨⟨(R Z506 u76 76),Z3566,Z7779,(R Z506 u76 76)⟩,⟨Z1409,(R (R Z5038 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2222,Z5864,Z2222,Z2222⟩,⟨Z2852,Z6820,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3030,Z7131,(R u1 Z37 1)⟩,⟨(R Z934 u81 81),Z3875,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1594 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),Z6182,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z262,Z3158,Z7543,Z262⟩,⟨Z1170,Z4852,Z1170,Z1170⟩,⟨Z1943,Z5434,Z1943,Z1943⟩,⟨(R u49 Z2578 49),Z6482,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z380,Z3390,Z7692,Z380⟩,⟨Z1315,(R (R Z4960 u12 12) u76 76),Z1315,Z1315⟩,⟨(R u45 Z2090 45),Z5660,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2776,Z6662,Z2776,Z2776⟩⟩,⟨⟨Z557,Z3633,Z7818,Z557⟩,⟨Z1452,(R (R Z5057 u20 20) u84 84),Z1452,Z1452⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨Z2879,Z6843,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3049,Z7259,(R u65 Z69 65)⟩,⟨(R Z988 u81 81),(R (R Z4744 u12 12) u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1756,(R (R Z5345 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6258,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z289,(R Z3261 u128 128),Z7605,Z289⟩,⟨Z1201,Z4902,Z1201,Z1201⟩,⟨Z1969,Z5478,Z1969,Z1969⟩,⟨(R u113 Z2616 113),Z6540,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3456,Z7723,(R u80 Z396 80)⟩,⟨Z1355,(R (R Z4980 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2160,Z5739,Z2160,Z2160⟩,⟨(R Z2810 u39 39),Z6720,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z692 u16 16),Z3716,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),Z5116,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6004,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u113 Z2934 113),Z6866,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3066,Z7357,(R u65 Z116 65)⟩,⟨Z1116,Z4773,Z1116,Z1116⟩,⟨(R u36 Z1820 36),(R (R Z5368 u20 20) u84 84),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2506 113),Z6378,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z317,(R u64 Z3279 64),Z7643,Z317⟩,⟨(R Z1227 u20 20),(R (R (R (R Z4921 u12 12) u20 20) u76 76) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2020 103),Z5541,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2681,Z6578,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3503,Z7748,Z459⟩,⟨Z1383,(R (R Z5001 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2184,Z5801,Z2184,Z2184⟩,⟨Z2831,Z6756,Z2831,Z2831⟩⟩,⟨⟨Z776,Z3774,Z776,Z776⟩,⟨(R u29 Z1508 29),(R (R Z5194 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2316 109),Z6054,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2978,Z6913,Z2978,Z2978⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3005,Z7017,(R u1 Z9 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z3847,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1566 29),Z5267,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6134,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3101 u128 128),Z7522,(R u1 Z195 1)⟩,⟨Z1143,Z4815,Z1143,Z1143⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z5412 u20 20) u84 84),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2551 113),Z6451,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z357,Z3353,Z7669,Z357⟩,⟨(R u29 Z1261 29),(R (R (R (R Z4946 u12 12) u20 20) u76 76) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2058 103),Z5634,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2760,Z6622,Z2760,Z2760⟩⟩,⟨⟨Z510,Z3585,Z7788,Z510⟩,⟨Z1413,(R (R Z5043 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2229,Z5868,Z2229,Z2229⟩,⟨Z2856,Z6826,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3034,Z7165,(R u1 Z41 1)⟩,⟨(R (R Z958 u17 17) u20 20),Z3882,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z5324 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2386 45),Z6198,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z268,Z3201,Z7549,Z268⟩,⟨Z1180,Z4857,Z1180,Z1180⟩,⟨Z1949,Z5439,Z1949,Z1949⟩,⟨(R u49 Z2588 49),Z6498,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3397,Z7698,(R u80 Z384 80)⟩,⟨Z1327,(R (R Z4965 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5705,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,Z6676,Z2780,Z2780⟩⟩,⟨⟨(R Z561 u76 76),Z3645,Z7833,(R Z561 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5070,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u36 Z2247 36),Z5980,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z2888 u128 128),Z6849,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3053 64),Z7308,Z88⟩,⟨(R u93 Z1076 93),(R (R Z4749 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z5349 u20 20) u84 84),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R Z2457 u16 16),Z6274,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z293,(R u64 Z3267 64),Z7614,Z293⟩,⟨Z1209,(R (R Z4906 u12 12) u76 76),Z1209,Z1209⟩,⟨Z1974,Z5504,Z1974,Z1974⟩,⟨(R u36 Z2636 36),Z6548,(R u36 Z2636 36),(R u36 Z2636 36)⟩⟩,⟨⟨Z402,Z3463,Z7733,Z402⟩,⟨Z1359,(R (R Z4986 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2165,Z5743,Z2165,Z2165⟩,⟨(R u103 Z2816 103),Z6727,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z696,Z3733,Z696,Z696⟩,⟨(R u93 Z1495 93),Z5124,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2298 45),Z6012,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2958,Z6874,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3070 64),Z7377,(R u65 Z126 65)⟩,⟨Z1120,(R (R Z4786 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u36 Z1824 36),(R (R Z5383 u20 20) u84 84),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2512 113),Z6402,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z329,(R u64 Z3283 64),Z7647,Z329⟩,⟨Z1235,(R (R Z4925 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u103 Z2025 103),Z5584,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2713 113),Z6586,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z3528,Z7754,Z478⟩,⟨Z1392,(R (R Z5007 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2188,Z5806,Z2188,Z2188⟩,⟨Z2840,Z6796,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z811 80),Z3797,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1528 93),(R (R Z5206 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2320 109),Z6066,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2984,Z6974,Z2984,Z2984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3020,Z7029,(R u65 Z20 65)⟩,⟨Z926,Z3854,Z926,Z926⟩,⟨(R u93 Z1580 93),Z5308,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z6146,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u45 (R u29 Z3115 29) 45),Z7527,(R u65 Z232 65)⟩,⟨Z1147,Z4829,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5416 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2555 113),Z6460,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z365,Z3372,Z7676,Z365⟩,⟨(R u93 Z1287 93),(R (R (R (R Z4950 u12 12) u20 20) u76 76) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2065 103),Z5641,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2768,Z6638,Z2768,Z2768⟩⟩,⟨⟨Z531,Z3594,Z7800,Z531⟩,⟨Z1426,(R (R Z5047 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2233,Z5872,Z2233,Z2233⟩,⟨(R u64 Z2860 64),Z6832,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3041,Z7239,(R u1 Z45 1)⟩,⟨Z979,(R (R Z4734 u12 12) u76 76),Z979,Z979⟩,⟨(R u80 Z1649 80),(R (R Z5328 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2409 109),Z6214,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z276,(R Z3208 u128 128),Z7573,Z276⟩,⟨Z1190,Z4888,Z1190,Z1190⟩,⟨Z1957,Z5458,Z1957,Z1957⟩,⟨(R u113 Z2602 113),Z6508,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3422,Z7705,(R u80 Z388 80)⟩,⟨Z1337,(R (R Z4970 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2136,Z5721,Z2136,Z2136⟩,⟨Z2784,Z6684,Z2784,Z2784⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3672,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5084 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u36 Z2259 36),Z5988,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z2892 u128 128),Z6854,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3057 64),Z7333,(R u1 Z92 1)⟩,⟨(R Z1091 u81 81),Z4755,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1765,(R (R Z5356 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u80 Z2479 80),Z6358,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z297,(R u64 Z3271 64),Z7633,Z297⟩,⟨Z1216,(R (R Z4910 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u103 Z2006 103),Z5521,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2659,Z6556,Z2659,Z2659⟩⟩,⟨⟨Z429,Z3489,Z7737,Z429⟩,⟨Z1366,(R (R Z4990 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2174,Z5747,Z2174,Z2174⟩,⟨Z2820,Z6738,Z2820,Z2820⟩⟩,⟨⟨Z724,Z3761,Z724,Z724⟩,⟨(R u93 Z1499 93),Z5145,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2303 45),Z6020,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2967,Z6889,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3080,Z7388,(R u65 Z130 65)⟩,⟨Z1125,(R (R Z4795 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u36 Z1828 36),(R (R Z5388 u20 20) u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2523 49),Z6416,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z334,Z3318,Z7653,Z334⟩,⟨Z1242,(R (R Z4931 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u103 Z2029 103),Z5591,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2731,Z6594,Z2731,Z2731⟩⟩,⟨⟨(R Z485 u12 12),Z3538,Z7763,(R Z485 u12 12)⟩,⟨Z1396,(R (R Z5011 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2199,Z5814,Z2199,Z2199⟩,⟨Z2844,Z6801,Z2844,Z2844⟩⟩,⟨⟨(R u80 Z818 80),Z3813,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1532 93),Z5216,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2988,Z6978,Z2988,Z2988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3024,Z7110,(R u65 Z28 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z3861,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z5312,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),Z6154,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z247,(R u109 (R u93 Z3141 93) 109),Z7539,Z247⟩,⟨Z1155,Z4837,Z1155,Z1155⟩,⟨Z1931,Z5424,Z1931,Z1931⟩,⟨Z2574,Z6470,Z2574,Z2574⟩⟩,⟨⟨(R Z374 u16 16),Z3384,Z7688,(R Z374 u16 16)⟩,⟨(R Z1304 u81 81),(R (R Z4954 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2072,Z5650,Z2072,Z2072⟩,⟨Z2772,Z6654,Z2772,Z2772⟩⟩,⟨⟨(R Z537 u12 12),Z3615,Z7806,(R Z537 u12 12)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z5053 u12 12) u76 76),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2238,Z5958,Z2238,Z2238⟩,⟨Z2872,Z6839,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3045,Z7249,(R u65 Z65 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z4738 u12 12) u76 76),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u36 Z1725 36),(R (R Z5336 u20 20) u84 84),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6245,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z285,Z3237,Z7589,Z285⟩,⟨Z1197,Z4898,Z1197,Z1197⟩,⟨Z1965,Z5463,Z1965,Z1965⟩,⟨(R u113 Z2612 113),Z6524,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z392,Z3451,Z7709,Z392⟩,⟨Z1348,(R (R Z4976 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2156,Z5734,Z2156,Z2156⟩,⟨Z2796,Z6696,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3707,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5093,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2274,Z5996,Z2274,Z2274⟩,⟨(R u113 Z2921 113),Z6860,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3061,Z7340,(R u1 Z102 1)⟩,⟨Z1107,Z4764,Z1107,Z1107⟩,⟨(R u103 Z1809 103),(R (R Z5361 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2495 49),Z6368,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z303,(R u64 Z3275 64),Z7637,Z303⟩,⟨(R Z1223 u20 20),(R (R Z4917 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2013 103),Z5531,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6570,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3496,Z7743,(R u65 Z446 65)⟩,⟨Z1374,(R (R Z4996 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2179,Z5751,Z2179,Z2179⟩,⟨(R u103 Z2827 103),Z6742,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3767,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1504 29),Z5163,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2312 45),Z6034,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2972,Z6905,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3087,Z7496,(R (R Z162 u12 12) u20 20)⟩,⟨Z1132,Z4800,Z1132,Z1132⟩,⟨(R u36 Z1832 36),(R (R Z5401 u20 20) u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2527 49),Z6426,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3325,Z7660,(R u103 Z342 103)⟩,⟨(R Z1249 u84 84),(R (R Z4936 u12 12) u76 76),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u36 Z2043 36),Z5601,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2744,Z6606,Z2744,Z2744⟩⟩,⟨⟨Z502,Z3546,Z7773,Z502⟩,⟨Z1405,(R (R Z5026 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2217,Z5857,Z2217,Z2217⟩,⟨(R u64 Z2848 64),Z6812,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3820,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1536 93),Z5240,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2329,Z6102,Z2329,Z2329⟩,⟨Z2992,Z6996,Z2992,Z2992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2997,Z7012,(R u1 Z4 1)⟩,⟨Z883,Z3830,Z883,Z883⟩,⟨(R u29 Z1557 29),Z5264,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6126,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3098,Z7507,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1137,Z4809,Z1137,Z1137⟩,⟨(R u36 Z1837 36),(R (R Z5408 u20 20) u84 84),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z353,Z3337,Z7665,Z353⟩,⟨Z1254,(R (R (R (R Z4941 u12 12) u20 20) u76 76) u84 84),Z1254,Z1254⟩,⟨(R u36 Z2048 36),Z5618,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2756,Z6616,Z2756,Z2756⟩⟩,⟨⟨(R Z507 u76 76),Z3575,Z7782,(R Z507 u76 76)⟩,⟨Z1410,(R (R Z5039 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2223,Z5865,Z2223,Z2223⟩,⟨Z2853,Z6821,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3031,Z7139,(R u1 Z38 1)⟩,⟨Z936,Z3879,Z936,Z936⟩,⟨(R u93 Z1595 93),(R (R Z5320 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2382,Z6186,Z2382,Z2382⟩⟩,⟨⟨Z263,(R u64 Z3169 64),Z7544,Z263⟩,⟨Z1172,Z4854,Z1172,Z1172⟩,⟨Z1945,Z5436,Z1945,Z1945⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3392,Z7693,(R u80 Z381 80)⟩,⟨Z1321,(R (R Z4962 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5662,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2777,Z6664,Z2777,Z2777⟩⟩,⟨⟨Z558,Z3635,Z7824,Z558⟩,⟨(R (R Z1460 u76 76) u84 84),Z5060,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2243,Z5968,Z2243,Z2243⟩,⟨Z2882,Z6845,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3050,Z7266,(R u65 Z70 65)⟩,⟨Z1042,(R (R Z4745 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1757,(R (R Z5346 u20 20) u84 84),Z1757,Z1757⟩,⟨(R u109 Z2424 109),Z6262,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z290,Z3263,Z7607,Z290⟩,⟨Z1203,Z4903,Z1203,Z1203⟩,⟨Z1971,Z5479,Z1971,Z1971⟩,⟨(R u113 Z2617 113),Z6542,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3458,Z7724,(R u80 Z397 80)⟩,⟨Z1356,(R (R Z4982 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2161,Z5740,Z2161,Z2161⟩,⟨(R Z2811 u39 39),Z6721,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z693 u16 16),Z3719,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),Z5118,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6006,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u113 Z2939 113),Z6869,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3067,Z7370,(R u65 Z117 65)⟩,⟨Z1117,Z4783,Z1117,Z1117⟩,⟨(R u36 Z1821 36),(R (R Z5370 u20 20) u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z321,(R u64 Z3280 64),Z7644,Z321⟩,⟨Z1229,(R (R Z4922 u12 12) u76 76),Z1229,Z1229⟩,⟨(R u103 Z2021 103),Z5553,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2682 49),Z6580,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z3505,Z7749,Z465⟩,⟨Z1388,(R (R Z5003 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2185,Z5803,Z2185,Z2185⟩,⟨(R u103 Z2832 103),Z6758,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z805 80),Z3793,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1509 29),(R (R Z5195 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2317 109),Z6058,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2979,Z6951,Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3006,Z7019,(R u1 Z12 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z3849,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1567 29),Z5279,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6138,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3102,Z7523,(R u65 Z221 65)⟩,⟨Z1144,Z4820,Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5413 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2552 113),Z6454,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z359,Z3355,Z7670,Z359⟩,⟨(R u29 Z1266 29),(R (R (R (R Z4947 u12 12) u20 20) u76 76) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2059 103),Z5635,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2762,Z6630,Z2762,Z2762⟩⟩,⟨⟨(R Z511 u76 76),Z3586,Z7789,(R Z511 u76 76)⟩,⟨Z1414,(R (R Z5044 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2230,Z5869,Z2230,Z2230⟩,⟨(R u64 Z2857 64),Z6829,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3035,Z7207,(R u1 Z42 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z3885,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u80 Z1638 80),(R (R Z5325 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2394 45),Z6202,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z269,(R Z3205 u128 128),Z7557,Z269⟩,⟨Z1181,Z4858,Z1181,Z1181⟩,⟨Z1950,Z5440,Z1950,Z1950⟩,⟨(R u49 Z2589 49),Z6500,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z3401,Z7699,Z385⟩,⟨Z1328,(R (R Z4966 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u109 Z2122 109),Z5706,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,Z6678,Z2781,Z2781⟩⟩,⟨⟨(R Z562 u76 76),Z3647,Z7835,(R Z562 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5073 u20 20) u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2248,Z5982,Z2248,Z2248⟩,⟨Z2889,Z6850,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3054,Z7312,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R (R Z4750 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z5350 u20 20) u84 84),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u80 Z2468 80),Z6278,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z294,(R u64 Z3268 64),Z7623,Z294⟩,⟨Z1210,(R (R Z4907 u12 12) u76 76),Z1210,Z1210⟩,⟨Z1975,Z5505,Z1975,Z1975⟩,⟨(R u36 Z2640 36),Z6550,(R u36 Z2640 36),(R u36 Z2640 36)⟩⟩,⟨⟨Z406,Z3464,Z7734,Z406⟩,⟨Z1360,(R (R Z4987 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2170,Z5744,Z2170,Z2170⟩,⟨Z2817,Z6728,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z708 80),Z3756,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1496 93),Z5126,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z6014,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2959,Z6875,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3071 64),Z7378,(R u65 Z127 65)⟩,⟨Z1121,(R (R Z4788 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u36 Z1825 36),(R (R Z5385 u20 20) u84 84),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2515 113),Z6410,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z330 103),(R u64 Z3284 64),Z7648,(R u103 Z330 103)⟩,⟨Z1236,(R (R Z4926 u12 12) u76 76),Z1236,Z1236⟩,⟨(R u103 Z2026 103),Z5585,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2714 113),Z6588,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3531,Z7757,(R Z480 u12 12)⟩,⟨Z1393,(R (R Z5008 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2189,Z5811,Z2189,Z2189⟩,⟨Z2841,Z6797,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z812 80),Z3800,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1529 93),(R (R Z5207 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6070,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2985,Z6975,Z2985,Z2985⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3021,Z7060,(R u65 Z21 65)⟩,⟨Z927,Z3855,Z927,Z927⟩,⟨(R u93 Z1581 93),Z5309,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z6148,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u45 (R u29 Z3121 29) 45),Z7531,(R u65 Z233 65)⟩,⟨Z1148,Z4834,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5417 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2556 113),Z6462,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z366,Z3373,Z7678,Z366⟩,⟨(R u93 Z1292 93),(R (R (R (R Z4951 u12 12) u20 20) u76 76) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2066 103),Z5647,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2769,Z6640,Z2769,Z2769⟩⟩,⟨⟨(R Z533 u12 12),Z3595,Z7803,(R Z533 u12 12)⟩,⟨(R Z1435 u20 20),(R (R Z5049 u12 12) u76 76),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2235,Z5875,Z2235,Z2235⟩,⟨Z2867,Z6833,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3042,Z7240,(R u65 Z62 65)⟩,⟨Z980,(R (R (R (R Z4735 u12 12) u20 20) u76 76) u84 84),Z980,Z980⟩,⟨(R Z1654 u128 128),(R (R Z5329 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6218,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z277,Z3209,Z7574,Z277⟩,⟨Z1193,Z4891,Z1193,Z1193⟩,⟨Z1961,Z5460,Z1961,Z1961⟩,⟨(R u113 Z2603 113),Z6510,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z389,Z3427,Z7706,Z389⟩,⟨Z1344,(R (R Z4972 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2150,Z5722,Z2150,Z2150⟩,⟨Z2785,Z6690,Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3674,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5085 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2265 u12 12),Z5990,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2893,Z6856,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3058 64),Z7335,(R u1 Z99 1)⟩,⟨Z1095,Z4757,Z1095,Z1095⟩,⟨(R u36 Z1774 36),(R (R Z5357 u20 20) u84 84),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2482 u128 128),Z6360,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z298,(R u64 Z3272 64),Z7634,Z298⟩,⟨Z1217,(R (R Z4912 u12 12) u76 76),Z1217,Z1217⟩,⟨(R u103 Z2008 103),Z5523,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2665,Z6558,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z434 65),Z3491,Z7738,(R u65 Z434 65)⟩,⟨Z1368,(R (R Z4991 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2176,Z5748,Z2176,Z2176⟩,⟨(R u103 Z2821 103),Z6739,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z745 u16 16),Z3762,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5146,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),Z6022,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2968,Z6890,Z2968,Z2968⟩⟩⟩,⟨⟨⟨Z139,Z3081,Z7389,Z139⟩,⟨Z1127,(R (R Z4796 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u36 Z1829 36),(R (R Z5389 u20 20) u84 84),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3319,Z7654,(R u103 Z335 103)⟩,⟨Z1243,(R (R Z4933 u12 12) u76 76),Z1243,Z1243⟩,⟨Z2030,Z5594,Z2030,Z2030⟩,⟨Z2734,Z6596,Z2734,Z2734⟩⟩,⟨⟨Z491,Z3540,Z7769,Z491⟩,⟨Z1400,(R (R Z5022 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2209,Z5815,Z2209,Z2209⟩,⟨(R u64 Z2845 64),Z6802,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z819 80),Z3814,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1533 93),Z5219,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2989,Z6979,Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3026,Z7111,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z931 u81 81) u84 84),Z3866,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),Z6156,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z249,(R u109 (R u93 Z3147 93) 109),Z7540,Z249⟩,⟨Z1158,Z4838,Z1158,Z1158⟩,⟨Z1936,Z5425,Z1936,Z1936⟩,⟨Z2575,Z6472,Z2575,Z2575⟩⟩,⟨⟨(R Z377 u16 16),Z3385,Z7689,(R Z377 u16 16)⟩,⟨Z1307,(R (R Z4955 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2076,Z5651,Z2076,Z2076⟩,⟨Z2773,Z6656,Z2773,Z2773⟩⟩,⟨⟨Z551,Z3617,Z7808,Z551⟩,⟨Z1440,(R (R Z5054 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2239,Z5960,Z2239,Z2239⟩,⟨Z2873,Z6840,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3046,Z7251,(R u65 Z66 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z4739 u12 12) u76 76),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u36 Z1727 36),(R (R Z5337 u20 20) u84 84),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u109 Z2420 109),Z6246,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z286,(R Z3258 u128 128),Z7590,Z286⟩,⟨Z1198,Z4899,Z1198,Z1198⟩,⟨Z1966,Z5474,Z1966,Z1966⟩,⟨(R u113 Z2613 113),Z6534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u80 Z393 80),Z3452,Z7713,(R u80 Z393 80)⟩,⟨Z1349,(R (R Z4977 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2157,Z5735,Z2157,Z2157⟩,⟨Z2802,Z6704,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3708,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),Z5099,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2280,Z5998,Z2280,Z2280⟩,⟨(R u113 Z2927 113),Z6861,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3063 64),Z7345,(R u1 Z103 1)⟩,⟨Z1108,Z4765,Z1108,Z1108⟩,⟨(R u103 Z1810 103),(R (R Z5362 u20 20) u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2496 49),Z6370,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z306,(R u64 Z3276 64),Z7638,Z306⟩,⟨(R Z1224 u20 20),(R (R Z4918 u12 12) u76 76),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2015 103),Z5538,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2678 u84 84) u100 100),Z6572,(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z447 65),Z3498,Z7744,(R u65 Z447 65)⟩,⟨Z1376,(R (R Z4998 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2180,Z5752,Z2180,Z2180⟩,⟨Z2828,Z6743,Z2828,Z2828⟩⟩,⟨⟨Z750,Z3769,Z750,Z750⟩,⟨(R u29 Z1505 29),Z5175,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z6038,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,Z6907,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3088,Z7502,(R (R Z188 u76 76) u84 84)⟩,⟨Z1133,Z4801,Z1133,Z1133⟩,⟨(R u36 Z1833 36),(R (R Z5404 u20 20) u84 84),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3327,Z7661,(R u103 Z344 103)⟩,⟨(R Z1250 u84 84),(R (R (R (R Z4937 u12 12) u20 20) u76 76) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2044,Z5604,Z2044,Z2044⟩,⟨Z2748,Z6608,Z2748,Z2748⟩⟩,⟨⟨Z503,Z3547,Z7774,Z503⟩,⟨Z1406,(R (R Z5027 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2218,Z5859,Z2218,Z2218⟩,⟨(R u64 Z2849 64),Z6813,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3821,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6106,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2993,Z7002,Z2993,Z2993⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2998,Z7013,(R u1 Z5 1)⟩,⟨Z900,Z3842,Z900,Z900⟩,⟨(R u29 Z1564 29),Z5265,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6130,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z3099 u128 128),Z7514,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1140,Z4810,Z1140,Z1140⟩,⟨(R u36 Z1838 36),(R (R Z5410 u20 20) u84 84),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2549 113),Z6438,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z354,Z3351,Z7667,Z354⟩,⟨(R u29 Z1255 29),(R (R (R (R Z4943 u12 12) u20 20) u76 76) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u36 Z2049 36),Z5621,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2757,Z6618,Z2757,Z2757⟩⟩,⟨⟨(R Z508 u76 76),Z3581,Z7784,(R Z508 u76 76)⟩,⟨Z1411,(R (R Z5040 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨(R u64 Z2854 64),Z6822,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3032,Z7145,(R u1 Z39 1)⟩,⟨Z954,Z3880,Z954,Z954⟩,⟨Z1606,(R (R Z5322 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6192,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z266,(R u64 Z3173 64),Z7547,Z266⟩,⟨Z1175,Z4855,Z1175,Z1175⟩,⟨Z1947,Z5437,Z1947,Z1947⟩,⟨(R u49 Z2586 49),Z6494,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z382,Z3393,Z7694,Z382⟩,⟨Z1322,(R (R Z4963 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z5703,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2778,Z6668,Z2778,Z2778⟩⟩,⟨⟨(R Z559 u76 76),Z3639,Z7825,(R Z559 u76 76)⟩,⟨(R Z1462 u76 76),Z5067,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u36 Z2244 36),Z5974,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z2885,Z6846,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3051,Z7267,(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R (R Z4747 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1758,(R (R Z5347 u20 20) u84 84),Z1758,Z1758⟩,⟨Z2435,Z6270,Z2435,Z2435⟩⟩,⟨⟨Z291,(R u64 Z3265 64),Z7609,Z291⟩,⟨Z1204,(R (R Z4904 u12 12) u76 76),Z1204,Z1204⟩,⟨Z1972,Z5499,Z1972,Z1972⟩,⟨Z2626,Z6544,Z2626,Z2626⟩⟩,⟨⟨Z398,Z3460,Z7725,Z398⟩,⟨Z1357,(R (R Z4984 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2162,Z5741,Z2162,Z2162⟩,⟨(R Z2812 u39 39),Z6723,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z694 u16 16),Z3722,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5121,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6008,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z2942,Z6871,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3068,Z7372,(R u65 Z118 65)⟩,⟨Z1118,(R (R Z4784 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u36 Z1822 36),(R (R Z5371 u20 20) u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2508 113),Z6386,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z323 u39 39),(R u64 Z3281 64),Z7645,(R Z323 u39 39)⟩,⟨Z1230,(R (R Z4923 u12 12) u76 76),Z1230,Z1230⟩,⟨(R u103 Z2022 103),Z5581,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2687 49),Z6582,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z466,Z3506,Z7750,Z466⟩,⟨Z1390,(R (R Z5005 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2186,Z5804,Z2186,Z2186⟩,⟨(R u103 Z2833 103),Z6759,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z806 80),Z3794,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),(R (R Z5204 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2982,Z6971,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3009,Z7022,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z906 u17 17) u20 20),Z3850,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),Z5301,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z6140,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3103 u128 128),Z7524,(R u65 Z226 65)⟩,⟨Z1145,Z4822,Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R (R Z5414 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2553 113),Z6456,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z360,Z3357,Z7673,Z360⟩,⟨(R u93 Z1281 93),(R (R (R (R Z4948 u12 12) u20 20) u76 76) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2060 103),Z5636,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2763,Z6632,Z2763,Z2763⟩⟩,⟨⟨Z512,Z3589,Z7797,Z512⟩,⟨Z1417,(R (R Z5045 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2231,Z5870,Z2231,Z2231⟩,⟨(R u64 Z2858 64),Z6830,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3037,Z7217,(R u1 Z43 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z3887,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u80 Z1640 80),(R (R Z5326 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2395 45),Z6206,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z270,(R Z3206 u128 128),Z7559,Z270⟩,⟨Z1184,Z4872,Z1184,Z1184⟩,⟨Z1951,Z5441,Z1951,Z1951⟩,⟨(R u49 Z2590 49),Z6502,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z3413,Z7700,Z386⟩,⟨Z1330,(R (R Z4967 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z5718,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2782,Z6680,Z2782,Z2782⟩⟩,⟨⟨(R Z563 u76 76),Z3651,Z7844,(R Z563 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5075 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u36 Z2253 36),Z5984,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z2890 u128 128),Z6851,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3055,Z7315,(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z4753,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5351 u20 20) u84 84),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u80 Z2474 80),Z6350,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z295,(R u64 Z3269 64),Z7624,Z295⟩,⟨Z1211,(R (R Z4908 u12 12) u76 76),Z1211,Z1211⟩,⟨Z1976,Z5506,Z1976,Z1976⟩,⟨(R u36 Z2642 36),Z6552,(R u36 Z2642 36),(R u36 Z2642 36)⟩⟩,⟨⟨(R u1 Z408 1),Z3465,Z7735,(R u1 Z408 1)⟩,⟨Z1362,(R (R Z4988 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2171,Z5745,Z2171,Z2171⟩,⟨Z2818,Z6736,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z712 80),Z3758,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1497 93),Z5142,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2300 45),Z6016,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2962,Z6876,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3072,Z7379,(R u65 Z128 65)⟩,⟨Z1122,(R (R Z4790 u20 20) u84 84),Z1122,Z1122⟩,⟨(R u36 Z1826 36),(R (R Z5386 u20 20) u84 84),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6412,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z332,(R u64 Z3288 64),Z7649,Z332⟩,⟨Z1237,(R (R Z4928 u12 12) u76 76),Z1237,Z1237⟩,⟨(R u103 Z2027 103),Z5586,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2719 113),Z6590,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3533,Z7760,(R Z481 u12 12)⟩,⟨Z1394,(R (R Z5009 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2197,Z5812,Z2197,Z2197⟩,⟨(R u64 Z2842 64),Z6798,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z813 80),Z3810,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),Z5209,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),Z6074,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2986,Z6976,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3022,Z7087,(R u65 Z24 65)⟩,⟨Z928,Z3857,Z928,Z928⟩,⟨(R u93 Z1582 93),Z5310,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2359 109),Z6150,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z239 65),(R u45 (R u29 Z3124 29) 45),Z7532,(R u65 Z239 65)⟩,⟨Z1149,Z4835,Z1149,Z1149⟩,⟨Z1924,Z5418,Z1924,Z1924⟩,⟨(R u113 Z2557 113),Z6464,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z369,Z3375,Z7679,Z369⟩,⟨(R u93 Z1293 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z5648,Z2070,Z2070⟩,⟨Z2770,Z6641,Z2770,Z2770⟩⟩,⟨⟨(R Z535 u12 12),Z3613,Z7804,(R Z535 u12 12)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5051 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2236,Z5954,Z2236,Z2236⟩,⟨Z2869,Z6834,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3043,Z7242,(R u65 Z63 65)⟩,⟨Z981,(R (R Z4736 u12 12) u76 76),Z981,Z981⟩,⟨Z1712,(R (R Z5333 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u109 Z2411 109),Z6224,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z281,Z3211,Z7580,Z281⟩,⟨Z1195,Z4895,Z1195,Z1195⟩,⟨Z1962,Z5461,Z1962,Z1962⟩,⟨(R u113 Z2604 113),Z6512,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3428,Z7707,(R u80 Z390 80)⟩,⟨Z1346,(R (R Z4973 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2151,Z5723,Z2151,Z2151⟩,⟨Z2786,Z6692,Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3675,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,Z5992,Z2269,Z2269⟩,⟨(R u49 Z2895 49),Z6857,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3059 64),Z7336,(R u1 Z100 1)⟩,⟨Z1096,Z4759,Z1096,Z1096⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z5359 u20 20) u84 84),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2491 49),Z6362,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z299,(R u64 Z3273 64),Z7635,Z299⟩,⟨Z1221,(R (R Z4914 u12 12) u76 76),Z1221,Z1221⟩,⟨(R u103 Z2009 103),Z5528,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2675 u100 100),Z6560,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3493,Z7741,(R u65 Z440 65)⟩,⟨Z1369,(R (R Z4993 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2177,Z5749,Z2177,Z2177⟩,⟨Z2822,Z6740,Z2822,Z2822⟩⟩,⟨⟨(R Z746 u16 16),Z3763,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z5147,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2307 45),Z6024,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2969,Z6893,Z2969,Z2969⟩⟩⟩,⟨⟨⟨Z141,Z3082,Z7390,Z141⟩,⟨Z1128,(R (R Z4797 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u36 Z1830 36),(R (R Z5399 u20 20) u84 84),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2525 49),Z6420,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3320,Z7655,(R u103 Z336 103)⟩,⟨Z1247,(R (R Z4934 u12 12) u76 76),Z1247,Z1247⟩,⟨(R u36 Z2041 36),Z5596,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2742,Z6602,Z2742,Z2742⟩⟩,⟨⟨Z492,Z3542,Z7770,Z492⟩,⟨Z1402,(R (R Z5023 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2210,Z5816,Z2210,Z2210⟩,⟨Z2846,Z6808,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z823 80),Z3816,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1534 93),Z5226,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2990,Z6984,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3028,Z7120,Z35⟩,⟨(R (R Z932 u81 81) u84 84),Z3868,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z6178,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z255,(R u109 (R u93 Z3150 93) 109),Z7541,Z255⟩,⟨Z1167,Z4846,Z1167,Z1167⟩,⟨Z1937,Z5427,Z1937,Z1937⟩,⟨(R u49 Z2576 49),Z6474,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3386,Z7690,(R Z378 u16 16)⟩,⟨Z1309,(R (R Z4957 u12 12) u76 76),Z1309,Z1309⟩,⟨(R Z2082 u100 100),Z5652,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2774,Z6658,Z2774,Z2774⟩⟩,⟨⟨Z554,Z3618,Z7809,Z554⟩,⟨Z1443,(R (R Z5055 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2240,Z5962,Z2240,Z2240⟩,⟨Z2876,Z6841,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3047,Z7253,(R u65 Z67 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z4740 u12 12) u76 76),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),(R (R Z5339 u20 20) u84 84),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u109 Z2421 109),Z6247,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z287,(R Z3259 u128 128),Z7592,Z287⟩,⟨Z1199,Z4900,Z1199,Z1199⟩,⟨Z1967,Z5476,Z1967,Z1967⟩,⟨(R u113 Z2614 113),Z6536,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3454,Z7714,(R u80 Z394 80)⟩,⟨Z1353,(R (R Z4978 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2158,Z5736,Z2158,Z2158⟩,⟨Z2805,Z6713,Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3710,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),Z5109,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6000,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u113 Z2928 113),Z6863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3064 64),Z7348,(R u1 Z104 1)⟩,⟨Z1111,Z4766,Z1111,Z1111⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z5364 u20 20) u84 84),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2499 49),Z6372,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z308,(R u64 Z3277 64),Z7639,Z308⟩,⟨Z1225,(R (R Z4919 u12 12) u76 76),Z1225,Z1225⟩,⟨(R u103 Z2016 103),Z5539,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2679 u84 84) u100 100),Z6574,(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z452 65),Z3500,Z7745,(R u65 Z452 65)⟩,⟨Z1377,(R (R Z4999 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2182,Z5796,Z2182,Z2182⟩,⟨(R u103 Z2829 103),Z6754,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3771,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1506 29),Z5188,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2975,Z6909,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3092,Z7503,(R (R Z189 u76 76) u100 100)⟩,⟨Z1134,Z4802,Z1134,Z1134⟩,⟨(R u36 Z1834 36),(R (R Z5405 u20 20) u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2529 49),Z6430,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3328,Z7662,(R u103 Z345 103)⟩,⟨Z1251,(R (R (R (R Z4938 u12 12) u20 20) u76 76) u84 84),Z1251,Z1251⟩,⟨Z2045,Z5605,Z2045,Z2045⟩,⟨Z2750,Z6610,Z2750,Z2750⟩⟩,⟨⟨Z504,Z3550,Z7776,Z504⟩,⟨Z1407,(R (R Z5028 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2219,Z5861,Z2219,Z2219⟩,⟨Z2850,Z6818,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z827 80),Z3822,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1554 29),Z5243,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6114,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2994,Z7004,Z2994,Z2994⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2999,Z7014,(R u1 Z8 1)⟩,⟨Z901,Z3843,Z901,Z901⟩,⟨(R u29 Z1565 29),Z5266,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6132,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z194,(R Z3100 u128 128),Z7519,Z194⟩,⟨Z1142,Z4812,Z1142,Z1142⟩,⟨Z1871,(R (R Z5411 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u113 Z2550 113),Z6450,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z356,Z3352,Z7668,Z356⟩,⟨(R u29 Z1260 29),(R (R (R (R Z4945 u12 12) u20 20) u76 76) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2050,Z5622,Z2050,Z2050⟩,⟨Z2759,Z6620,Z2759,Z2759⟩⟩,⟨⟨(R Z509 u76 76),Z3582,Z7785,(R Z509 u76 76)⟩,⟨Z1412,(R (R Z5041 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2225,Z5867,Z2225,Z2225⟩,⟨(R u64 Z2855 64),Z6823,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3033,Z7163,(R u1 Z40 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z3881,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u64 Z1624 64),(R (R Z5323 u20 20) u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2385 45),Z6194,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z267,Z3183,Z7548,Z267⟩,⟨Z1179,Z4856,Z1179,Z1179⟩,⟨Z1948,Z5438,Z1948,Z1948⟩,⟨(R u49 Z2587 49),Z6496,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z383,Z3395,Z7697,Z383⟩,⟨Z1323,(R (R Z4964 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u109 Z2116 109),Z5704,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2779,Z6674,Z2779,Z2779⟩⟩,⟨⟨(R Z560 u76 76),Z3641,Z7827,(R Z560 u76 76)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5069,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2245,Z5978,Z2245,Z2245⟩,⟨(R Z2887 u128 128),Z6848,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3052,Z7285,Z87⟩,⟨(R u93 Z1070 93),(R (R Z4748 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z5348 u20 20) u84 84),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u64 Z2452 64),Z6272,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z292,(R u64 Z3266 64),Z7613,Z292⟩,⟨Z1205,(R (R (R (R Z4905 u12 12) u20 20) u76 76) u84 84),Z1205,Z1205⟩,⟨Z1973,Z5503,Z1973,Z1973⟩,⟨Z2628,Z6546,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z399 80),Z3462,Z7727,(R u80 Z399 80)⟩,⟨Z1358,(R (R Z4985 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2164,Z5742,Z2164,Z2164⟩,⟨Z2815,Z6724,Z2815,Z2815⟩⟩,⟨⟨(R Z695 u16 16),Z3732,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5123,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2297 45),Z6010,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2946,Z6872,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3069 64),Z7374,(R u65 Z125 65)⟩,⟨Z1119,(R (R Z4785 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u36 Z1823 36),(R (R Z5372 u20 20) u84 84),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2511 113),Z6392,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z325 u39 39),(R u64 Z3282 64),Z7646,(R Z325 u39 39)⟩,⟨Z1231,(R (R Z4924 u12 12) u76 76),Z1231,Z1231⟩,⟨(R u103 Z2024 103),Z5582,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2708 113),Z6584,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z476,Z3527,Z7751,Z476⟩,⟨Z1391,(R (R Z5006 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2187,Z5805,Z2187,Z2187⟩,⟨Z2835,Z6774,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z807 80),Z3795,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),(R (R Z5205 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z6064,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2983,Z6972,Z2983,Z2983⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3018,Z7027,(R u65 Z19 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z3852,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),Z5307,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),Z6142,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3104 u128 128),Z7526,(R u65 Z227 65)⟩,⟨Z1146,Z4827,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R (R Z5415 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2554 113),Z6458,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z363,Z3359,Z7674,Z363⟩,⟨(R u93 Z1286 93),(R (R (R (R Z4949 u12 12) u20 20) u76 76) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2064 103),Z5637,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2764,Z6634,Z2764,Z2764⟩⟩,⟨⟨Z524,Z3591,Z7798,Z524⟩,⟨Z1420,(R (R Z5046 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2232,Z5871,Z2232,Z2232⟩,⟨Z2859,Z6831,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3038,Z7234,(R u1 Z44 1)⟩,⟨(R Z962 u17 17),(R (R Z4733 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1646 80),(R (R Z5327 u20 20) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2398 45),Z6210,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z273,(R Z3207 u128 128),Z7570,Z273⟩,⟨Z1186,Z4886,Z1186,Z1186⟩,⟨Z1956,Z5442,Z1956,Z1956⟩,⟨(R u49 Z2591 49),Z6504,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3417,Z7702,(R u80 Z387 80)⟩,⟨Z1335,(R (R Z4968 u12 12) u76 76),Z1335,Z1335⟩,⟨(R Z2133 u97 97),Z5719,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2783,Z6682,Z2783,Z2783⟩⟩,⟨⟨Z618,Z3661,Z7846,Z618⟩,⟨(R u29 Z1477 29),(R (R Z5081 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2254,Z5986,Z2254,Z2254⟩,⟨(R Z2891 u128 128),Z6853,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3056,Z7332,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z4754,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1763 u97 97),(R (R Z5352 u20 20) u84 84),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u80 Z2476 80),Z6354,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z296,(R u64 Z3270 64),Z7625,Z296⟩,⟨Z1215,(R (R Z4909 u12 12) u76 76),Z1215,Z1215⟩,⟨(R u103 Z2004 103),Z5512,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2650 u20 20),Z6554,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u1 Z421 1),Z3488,Z7736,(R u1 Z421 1)⟩,⟨Z1363,(R (R Z4989 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2173,Z5746,Z2173,Z2173⟩,⟨(R u103 Z2819 103),Z6737,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z722,Z3759,Z722,Z722⟩,⟨(R u93 Z1498 93),Z5144,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2302 45),Z6018,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2965,Z6878,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3076,Z7381,(R u65 Z129 65)⟩,⟨Z1124,(R (R Z4792 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u36 Z1827 36),(R (R Z5387 u20 20) u84 84),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2522,Z6414,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z333 103),Z3317,Z7652,(R u103 Z333 103)⟩,⟨Z1241,(R (R Z4930 u12 12) u76 76),Z1241,Z1241⟩,⟨(R u103 Z2028 103),Z5587,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2720 113),Z6592,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3536,Z7761,(R Z483 u12 12)⟩,⟨Z1395,(R (R Z5010 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2198,Z5813,Z2198,Z2198⟩,⟨Z2843,Z6799,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z817 80),Z3811,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1531 93),Z5213,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2323 109),Z6078,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2987,Z6977,Z2987,Z2987⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3023,Z7099,(R u65 Z25 65)⟩,⟨Z929,Z3860,Z929,Z929⟩,⟨(R u93 Z1583 93),Z5311,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),Z6152,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z244,(R u45 (R u29 Z3125 29) 45),Z7534,Z244⟩,⟨Z1154,Z4836,Z1154,Z1154⟩,⟨Z1925,Z5420,Z1925,Z1925⟩,⟨(R u113 Z2558 113),Z6466,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z372,Z3382,Z7680,Z372⟩,⟨(R u93 Z1299 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2071,Z5649,Z2071,Z2071⟩,⟨Z2771,Z6648,Z2771,Z2771⟩⟩,⟨⟨(R Z536 u12 12),Z3614,Z7805,(R Z536 u12 12)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5052 u12 12) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2237,Z5956,Z2237,Z2237⟩,⟨Z2870,Z6835,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3044,Z7248,(R u65 Z64 65)⟩,⟨Z982,(R (R Z4737 u12 12) u76 76),Z982,Z982⟩,⟨(R u36 Z1723 36),(R (R Z5334 u20 20) u84 84),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u109 Z2412 109),Z6242,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z282,(R u64 Z3216 64),Z7588,Z282⟩,⟨Z1196,Z4897,Z1196,Z1196⟩,⟨Z1963,Z5462,Z1963,Z1963⟩,⟨(R u113 Z2605 113),Z6514,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z391,Z3430,Z7708,Z391⟩,⟨Z1347,(R (R Z4975 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2152,Z5724,Z2152,Z2152⟩,⟨Z2787,Z6694,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3677,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5089,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2271,Z5994,Z2271,Z2271⟩,⟨(R u49 Z2902 49),Z6858,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3060,Z7338,(R u1 Z101 1)⟩,⟨Z1102,Z4761,Z1102,Z1102⟩,⟨(R u103 Z1808 103),(R (R Z5360 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,(R u64 Z3274 64),Z7636,Z300⟩,⟨(R Z1222 u20 20),(R (R Z4915 u12 12) u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2010 103),Z5529,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2676 u84 84),Z6564,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3495,Z7742,(R u65 Z441 65)⟩,⟨Z1370,(R (R Z4995 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2178,Z5750,Z2178,Z2178⟩,⟨(R u103 Z2823 103),Z6741,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3765,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z5158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2310 45),Z6030,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2970,Z6894,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3086,Z7493,(R u36 Z148 36)⟩,⟨Z1131,Z4799,Z1131,Z1131⟩,⟨(R u36 Z1831 36),(R (R Z5400 u20 20) u84 84),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2526 49),Z6422,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3323,Z7657,(R u103 Z341 103)⟩,⟨(R Z1248 u84 84),(R (R Z4935 u12 12) u76 76),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u36 Z2042 36),Z5599,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2743,Z6604,Z2743,Z2743⟩⟩,⟨⟨Z495,Z3545,Z7771,Z495⟩,⟨Z1403,(R (R Z5025 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2212,Z5852,Z2212,Z2212⟩,⟨Z2847,Z6809,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3818,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5234,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2991,Z6993,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3029,Z7128,(R u1 Z36 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z3874,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z6180,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z261,(R u109 (R u93 Z3151 93) 109),Z7542,Z261⟩,⟨Z1169,Z4848,Z1169,Z1169⟩,⟨Z1940,Z5432,Z1940,Z1940⟩,⟨(R u49 Z2577 49),Z6478,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3388,Z7691,(R Z379 u16 16)⟩,⟨Z1310,(R (R Z4959 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u45 Z2084 45),Z5659,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,Z6660,Z2775,Z2775⟩⟩,⟨⟨Z556,Z3620,Z7810,Z556⟩,⟨Z1446,(R (R Z5056 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨Z2878,Z6842,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3048,Z7257,(R u65 Z68 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z4742 u12 12) u76 76),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1755,(R (R Z5341 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6254,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z288,(R Z3260 u128 128),Z7593,Z288⟩,⟨Z1200,Z4901,Z1200,Z1200⟩,⟨Z1968,Z5477,Z1968,Z1968⟩,⟨(R u113 Z2615 113),Z6538,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z395,Z3455,Z7715,Z395⟩,⟨Z1354,(R (R Z4979 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2159,Z5737,Z2159,Z2159⟩,⟨(R Z2808 u39 39),Z6719,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z671,Z3715,Z671,Z671⟩,⟨(R u93 Z1490 93),Z5111,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2291 u76 76),Z6002,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u113 Z2933 113),Z6864,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3065 64),Z7354,(R u65 Z115 65)⟩,⟨Z1114,Z4767,Z1114,Z1114⟩,⟨(R u36 Z1819 36),(R (R Z5366 u20 20) u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6374,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z314,(R u64 Z3278 64),Z7640,Z314⟩,⟨(R Z1226 u20 20),(R (R Z4920 u12 12) u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2019 103),Z5540,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2680 u84 84) u100 100),Z6576,(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩⟩,⟨⟨Z455,Z3501,Z7746,Z455⟩,⟨Z1380,(R (R Z5000 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2183,Z5799,Z2183,Z2183⟩,⟨(R u103 Z2830 103),Z6755,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z758 80),Z3773,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),(R (R Z5193 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2976,Z6911,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3093,Z7504,(R (R Z190 u84 84) u100 100)⟩,⟨Z1135,Z4804,Z1135,Z1135⟩,⟨(R u36 Z1835 36),(R (R Z5406 u20 20) u84 84),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3333,Z7663,(R u103 Z346 103)⟩,⟨(R Z1252 u84 84),(R (R (R (R Z4939 u12 12) u20 20) u76 76) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2046,Z5606,Z2046,Z2046⟩,⟨Z2753,Z6612,Z2753,Z2753⟩⟩,⟨⟨Z505,Z3564,Z7777,Z505⟩,⟨Z1408,(R (R Z5036 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2220,Z5863,Z2220,Z2220⟩,⟨(R u64 Z2851 64),Z6819,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3823,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1555 29),Z5244,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6118,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2995,Z7009,Z2995,Z2995⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39008 ok39008)
