import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s32245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 7674728322658879438870) (lf 57349)) (node (lf 31338296188937) (lf 963882476215304259) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515703) (lf 864791195556429868) (lf 1515703) (lf 1515703)) (node (lf 1646745) (lf 1071964473856475204) (lf 1646745) (lf 1646745))) (node (node (lf 40133315338247) (lf 3473749) (lf 6789149506826970382372) (lf 40133315338247)) (node (lf 88255274414894044026257412) (lf 7896017190651223769104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624272048) (lf 1144026467752575030) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990887) (lf 828737101985218568) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 734172511369134104) (lf 1062977067757174840) (lf 25840603750411)) (node (lf 90673421238059478307651620) (lf 7896017195049270280216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 891797947766325260) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 7231862344203410636812) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 107215270019116) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 123158188490780) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229187940496) (lf 135247849324571) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577798329) (lf 127553281196052) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1597579) (lf 3391789) (lf 792723697592205344) (lf 1597579)) (node (lf 1302683) (lf 7822104113566684741648) (lf 1302683) (lf 1302683)) (node (lf 1548467) (lf 139653010522156) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 1062963871671484496) (lf 1827019) (lf 1827019))) (node (node (lf 10268778629) (lf 3482023) (lf 7674674287159932289060) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 7822320286348798918672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 123159665180758) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 8707655911099364409352) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 954852741401444376) (lf 1044949476047454278) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 7822320290746845429784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510062301381) (lf 1062934733740933134) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976881) (lf 6051198666989325418510) (lf 7449976881) (lf 7449976881))) (node (node (lf 86321931657349) (lf 918841538044854318) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 7379472335485979164702) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 1071946881670430756) (lf 14295916741) (lf 14295916741)) (node (lf 1148555360443547838) (lf 9002839851673342902292) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 891809487940616224) (lf 10000343173)) (node (lf 18144022421519) (lf 6420178585559972954128) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094074925) (lf 1008923975952810030) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1130538762238869612) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3416479) (lf 1062977066414997540) (lf 24740957888523)) (node (lf 15637733513) (lf 6715317487938654404632) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 698136016694919176) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 9002902895471056437256) (lf 6912794663) (lf 6912794663))) (node (node (lf 44532435656717) (lf 107215269888028) (lf 9076897092324469669996) (lf 44532435656717)) (node (lf 91277957943850287122169894) (lf 7526983236581629083676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966988999) (lf 138004279754772) (lf 14966988999) (lf 14966988999)) (node (lf 9224480056519836713138) (lf 7674584203072756809742) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 954863182198366262) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 864791194616905758) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 828759098861748272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3178761) (lf 792716001010778134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3227975) (lf 936857579513495584) (lf 4764852231)) (node (lf 10625473221738958618640) (lf 7822194185559232315408) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4228243487) (lf 7896125296833490157620) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 1044916486537379848) (lf 17114587295) (lf 17114587295))) (node (node (lf 112709673787525) (lf 819744752043212816) (lf 1044949474571059248) (lf 112709673787525)) (node (lf 1044936280432214152) (lf 1144001176971493400) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595147913) (lf 138004279656456) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 666609712812425228) (lf 1925227) (lf 1925227))) (node (node (lf 97316510998665) (lf 819741998096760862) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288719377) (lf 7895990175650529263644) (lf 3288719377) (lf 3288719377)) (node (lf 1071978771065127054) (lf 1130533258909286422) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1684411688424226870) (lf 675621310113693716) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 6715326495144419672198) (lf 15033958435) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1144024267118673950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255893) (lf 882806692436803640) (lf 15101255893) (lf 15101255893)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1044943975268007958) (lf 77978150488493595035746308)) (node (lf 10268893333) (lf 139652204494915) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 918839888643194924) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 1130538759554515012) (lf 761883) (lf 761883))) (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 1044926384021225508) (lf 79791760533807327459983364)) (node (lf 12148056197) (lf 7527091316375616405520) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 139653010604086) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 127552475889672) (lf 1925315) (lf 1925315))) (node (node (lf 9961448974183116652550) (lf 774708756306296856) (lf 1044943978355015748) (lf 9961448974183116652550)) (node (lf 97318390292645) (lf 7379517368183718068248) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 1062934733606715404) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833036972) (lf 8707601870102859120652) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 46731190509587) (lf 918841537910636588) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308953267) (lf 7896107269240841109532) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 1130494776941264932) (lf 14430150867) (lf 14430150867)) (node (lf 2007225) (lf 6125057704176870785044) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1089541) (lf 3408175) (lf 936838887815544864) (lf 1089541)) (node (lf 18143888187405) (lf 5829873768000938803216) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564851) (lf 864791195690647598) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 129757942603884) (lf 2056403) (lf 2056403))) (node (node (lf 13490135177) (lf 3309941) (lf 7305793448880598712356) (lf 13490135177)) (node (lf 15503646887) (lf 7822338300747308433424) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 1008918480139419720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 7674674271766769500168) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854093) (lf 139648177823768) (lf 1062977068696698950) (lf 26939175854093)) (node (lf 8707709976289488437388) (lf 7822338305145354944536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 698140415546802196) (lf 130306960629957) (lf 130306960629957)) (node (lf 892977) (lf 7674521152677973508110) (lf 892977) (lf 892977))) (node (node (lf 117110136316053) (lf 105565197197364) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1008900885134540830) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804037) (lf 882796796832153638) (lf 14832804037) (lf 14832804037)) (node (lf 3187075) (lf 1044942875622146068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 1107982273275625504) (lf 11074117765)) (node (lf 86441664369572614550798358) (lf 7379409277394614468624) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499757) (lf 7379517383576880857140) (lf 499757) (lf 499757)) (node (lf 14832803997) (lf 6493884492663606050824) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3539325) (lf 9076861023945032040484) (lf 42334217707533)) (node (lf 12416491657) (lf 7822122132363240767512) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 85221278220296) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 918841536836894748) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524477583) (lf 6420241642551826022428) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988943) (lf 137998775877654) (lf 14966988943) (lf 14966988943)) (node (lf 7852433461) (lf 7674593210272011567118) (lf 7852433461) (lf 7852433461))) (node (node (lf 84022336846697872777953286) (lf 139650191876150) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 1008906382692761630) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650899) (lf 891809493645049904) (lf 16577650899) (lf 16577650899)) (node (lf 3293449) (lf 127553415413782) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 127557308121120) (lf 9597689991)) (node (lf 303139) (lf 6641611572038928285712) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 900825490804768822) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 6124994647185017716744) (lf 843877) (lf 843877))) (node (node (lf 95118293049477) (lf 107215269789712) (lf 1071984266475061296) (lf 95118293049477)) (node (lf 7181033515) (lf 7895981166252251250712) (lf 7181033515) (lf 7181033515)) (node (lf 15638012101) (lf 1098963530357309448) (lf 15638012101) (lf 15638012101)) (node (lf 15906726059) (lf 6051207673089068548108) (lf 15906726059) (lf 15906726059))) (node (node (lf 792713258540826760) (lf 900806791724818462) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783085) (lf 7379508363183486566428) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388905489) (lf 96767425511456) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783959) (lf 7231799298206673846292) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900678) (lf 17047224483) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 1008923974879068190) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843415) (lf 936849887965347896) (lf 1843415) (lf 1843415)) (node (lf 3326231) (lf 7231916392896497319958) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 8781587010278994346006) (lf 1335429)) (node (lf 10268876937) (lf 5829855753602429288464) (lf 10268876937) (lf 10268876937)) (node (lf 1581241) (lf 7822320301741961707564) (lf 1581241) (lf 1581241)) (node (lf 614427) (lf 138004280164422) (lf 614427) (lf 614427))) (node (node (lf 9740205143287027277828) (lf 3318163) (lf 7231916400593078714404) (lf 9740205143287027277828)) (node (lf 125906229502117) (lf 1144014370574352400) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 123158725656648) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 7674584199774221926408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671497359) (lf 810737553325326360) (lf 1044949475913236548) (lf 10671497359)) (node (lf 97318390243469) (lf 1144014371111223320) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 738675560569667598) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 8707655913298387664908) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801155093) (lf 123158389948460) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638579237) (lf 7896125283639350624284) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 7674584206371291693076) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 1107975676205760544) (lf 4630585349)) (node (lf 85837127663780156267462668) (lf 864776900026007568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 900825490267897902) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 134155989114996) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885804043) (lf 3277175) (lf 7674737337554715590692) (lf 2885804043)) (node (lf 11879637157) (lf 1144030863249014800) (lf 11879637157) (lf 11879637157)) (node (lf 47833655336967) (lf 1008923977697640520) (lf 47833655336967) (lf 47833655336967)) (node (lf 15369543845) (lf 9076626821371245559816) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361898505) (lf 774708756574732316) (lf 1071984268622544976) (lf 44531361898505)) (node (lf 61026184060967) (lf 1008923974476415000) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 747682760227078164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1990771) (lf 828740400520101902) (lf 1990771) (lf 1990771))) (node (node (lf 7822122132367603810436) (lf 954862082686738484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 7822203200455068467230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 936839992360697894) (lf 16443416725) (lf 16443416725)) (node (lf 3260675) (lf 1044949472692011028) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 127555697311776) (lf 13221798021)) (node (lf 999886538786652302) (lf 1008893187613507600) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 123158188687412) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 8707502788712033533960) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017446539126980612) (lf 702640711203520528) (lf 1108013062823002150) (lf 81000834017446539126980612)) (node (lf 15637881009) (lf 6641539518842936737816) (lf 15637881009) (lf 15637881009)) (node (lf 13490512069) (lf 1130494775062216712) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 1108013060809736200) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072136) (lf 963877533110681628) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040681615) (lf 1130500273559961622) (lf 16040681615) (lf 16040681615)) (node (lf 16443416757) (lf 9076590795872761413646) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985504407) (lf 112163072270412) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505339063) (lf 954868684722700318) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577650887) (lf 138004279984176) (lf 16577650887) (lf 16577650887)) (node (lf 3293453) (lf 6493992586751244533782) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 129757942218784) (lf 10134610055)) (node (lf 1400995) (lf 7822203192758487072784) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 123158188703798) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 7674521149379438624776) (lf 843843) (lf 843843))) (node (node (lf 6346382602072256233604) (lf 918841536031588368) (lf 7674728341350577111096) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 7379481339386699038744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 698139315498287116) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 738667307118886924) (lf 1941613) (lf 1941613))) (node (node (lf 936845489248256136) (lf 954849988058832926) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783057) (lf 864791194482688028) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027432137) (lf 138001863180320) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421719) (lf 8707538824106122330132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 13745439023113) (lf 918844288233209928) (lf 13745439023113) (lf 13745439023113)) (node (lf 171527639580696) (lf 7527055302971760164908) (lf 171527639580696) (lf 171527639580696)) (node (lf 1761433) (lf 1130534360702631992) (lf 1761433) (lf 1761433)) (node (lf 3440925) (lf 8707655918795945803798) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1099005862494502934) (lf 1335431)) (node (lf 1269787) (lf 6715299469142098378768) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 1008918478260371500) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 1107994370387132486) (lf 1810635) (lf 1810635))) (node (node (lf 13490004103) (lf 3309923) (lf 8781442902787499622436) (lf 13490004103)) (node (lf 56628540203047) (lf 963875883037933584) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 139651668508748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 7305658325498614562824) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 900809545872900120) (lf 1062977068562481220) (lf 96217938911367)) (node (lf 130304007577741) (lf 963875883574804504) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 891797947900542990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 8707754992490189996044) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840614172431630340) (lf 900815587817930787) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 1144031963565965340) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 1130517866685792292) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711431637323710524) (lf 7305739396888977145876) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 936839987327189024) (lf 2483200005)) (node (lf 990895282651873428) (lf 7895909104260166680592) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 1008916279371300910) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 1071986464089030764) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3187075) (lf 8707800041680603316260) (lf 13624270987)) (node (lf 11879637129) (lf 5829873772398985314328) (lf 11879637129) (lf 11879637129)) (node (lf 14430052551) (lf 139653010784332) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 9002893888271801679880) (lf 7449927751) (lf 7449927751))) (node (node (lf 18143082815497) (lf 810737553593761820) (lf 1099008067020685420) (lf 18143082815497)) (node (lf 34637770711055) (lf 6420178592157042720796) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898083468) (lf 882790749048438804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 6125057700878335901710) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957885309060) (lf 107215270101046) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 864790095105261598) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 1062940781927301158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 1108013061615042580) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 936856480001851424) (lf 2617319431)) (node (lf 18144022470681) (lf 6715389541134645952528) (lf 18144022470681) (lf 18144022470681)) (node (lf 864795044384964764) (lf 7896107282434980642868) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 6789068426640514777096) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 878296495001272336) (lf 1044942877501194288) (lf 95118293049483)) (node (lf 1044936280432230564) (lf 7526983234382605828120) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128107132035271) (lf 882790748243132424) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908967) (lf 9003083039456151584776) (lf 1908967) (lf 1908967))) (node (node (lf 114908697059469) (lf 774708756708950046) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959233624260750) (lf 1008900885000323100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159878) (lf 1130517865746268182) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1684411689229664342) (lf 9076734911060837531662) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118208171532435) (lf 116561320345684) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 7527172388865490616350) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 1098975076504469552) (lf 135804116164759) (lf 135804116164759)) (node (lf 3375377) (lf 7674584207470803320854) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 1108015258624950304) (lf 13355901063)) (node (lf 55528894341157) (lf 6715425569931664982032) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 7896107283534492270646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 9076473698983914684424) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 123158389719056) (lf 1044943977549709368) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 6715425574329711493144) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 747682759690207244) (lf 1663051) (lf 1663051)) (node (lf 892973) (lf 1062926485121400844) (lf 892973) (lf 892973))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 900825489059938332) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 15570526240) (lf 14027399313) (lf 14027399313)) (node (lf 9372058511608756486326) (lf 828743699054985236) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 31337759301641) (lf 963880277192015939) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526455) (lf 7379508371979579588652) (lf 12953526455) (lf 12953526455)) (node (lf 1745049) (lf 127556503429188) (lf 1745049) (lf 1745049)) (node (lf 3359007) (lf 1044936278686498838) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 1044942875756363798) (lf 155653)) (node (lf 10330428900450345598996) (lf 139651667558467) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526453) (lf 7379517379178834346028) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 1098986071620747332) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 40133852209159) (lf 3539285) (lf 7231871364596804927524) (lf 40133852209159)) (node (lf 12148121765) (lf 1008905282241593360) (lf 12148121765) (lf 12148121765)) (node (lf 106115490054320) (lf 1144030865799151670) (lf 106115490054320) (lf 106115490054320)) (node (lf 1892547) (lf 882780298318970888) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750407) (lf 702645109250031640) (lf 1108013064030961720) (lf 25840603750407)) (node (lf 90673421184014633310388236) (lf 1008905282778464280) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921925) (lf 936833944040112140) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307833233612) (lf 7305649320498383061004) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1220629) (lf 900814494413422636) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 139650862907420) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 135250333057056) (lf 1728595) (lf 1728595)) (node (lf 2023609) (lf 1062930883167911956) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1335443) (lf 3457325) (lf 828752495148040224) (lf 1335443)) (node (lf 1269907) (lf 7895891089861657165840) (lf 1269907) (lf 1269907)) (node (lf 1548459) (lf 864790096179003438) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 1071971070926241872) (lf 2056415) (lf 2056415))) (node (node (lf 13490004101) (lf 3506547) (lf 1044936279626022948) (lf 13490004101)) (node (lf 12282355879) (lf 7896107262643771342864) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 139652339597398) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 9002803816279254106120) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 954846689523949592) (lf 8707800060372300988486) (lf 1187857)) (node (lf 8707655931444491223180) (lf 7896107267041817853976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 1071941932995690510) (lf 130306155323589) (lf 130306155323589)) (node (lf 909393) (lf 675618011578810382) (lf 909393) (lf 909393))) (node (node (lf 99516339658901) (lf 123156980588590) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916693) (lf 792724804284579878) (lf 14295916693) (lf 14295916693)) (node (lf 1148555359906676926) (lf 9076626827968315326484) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 936845484885409824) (lf 11074084997)) (node (lf 34636831121423) (lf 6641539514444890226704) (lf 34636831121423) (lf 34636831121423)) (node (lf 4094074909) (lf 1144031964773924910) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1099009161364930670) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559941) (lf 3441021) (lf 1071984265669754916) (lf 15944059559941)) (node (lf 12416589989) (lf 864776900562878488) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 698139315229851656) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 9076689871766028861448) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 900805692213452828) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957880799342247591950) (lf 7822131141761518780444) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16040730823) (lf 1062934734143586324) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 1044925283033186318) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 963877534855512118) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 7379517371482252951582) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 1130504673351368752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 828744798566613014) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 127556636950560) (lf 2617434119)) (node (lf 10625473221738958618640) (lf 7895981161854204739600) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12953575607) (lf 7896161325630509187124) (lf 12953575607) (lf 12953575607)) (node (lf 15101321425) (lf 8707529810309797806088) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293082253) (lf 819734301515366416) (lf 8707800048277673082928) (lf 95118293082253)) (node (lf 1400875) (lf 864785696656031768) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 1062934733338279944) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 7231790286609372577804) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697043081) (lf 105564056305694) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288702993) (lf 1008901984511967260) (lf 3288702993) (lf 3288702993)) (node (lf 1071978770662473870) (lf 1071941933532561430) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114783987) (lf 6051207677487115059220) (lf 17114783987) (lf 17114783987))) (node (node (lf 7895918115861830975622) (lf 15033958563) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761493) (lf 1130511270958104632) (lf 1761493) (lf 1761493)) (node (lf 3277077) (lf 7674593214670058078230) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 8707754997987748134934) (lf 1106053)) (node (lf 10268893321) (lf 139652338729027) (lf 10268893321) (lf 10268893321)) (node (lf 1515701) (lf 963875884916981804) (lf 1515701) (lf 1515701)) (node (lf 778323) (lf 936857584546742342) (lf 778323) (lf 778323))) (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9002758795676143108132) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 7822239221555506102288) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 918844288031883336) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1062924286098145288) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879765196806) (lf 878296495538143256) (lf 8707755023276515573828) (lf 9961448981879765196806)) (node (lf 97318390292621) (lf 7527091320773662916632) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1071941932861472780) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 6494001588452941152268) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801122323) (lf 123156845396003) (lf 46732801122323) (lf 46732801122323)) (node (lf 16308920467) (lf 1008916278163341340) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 792723704772952100) (lf 16309199059) (lf 16309199059)) (node (lf 1908921) (lf 6493992585651732906004) (lf 1908921) (lf 1908921)))) (node (node (node (lf 872488965) (lf 3440943) (lf 127554354970656) (lf 872488965)) (node (lf 85837127537679366701088780) (lf 6346382602065745772560) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564843) (lf 7379517380278345973806) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 138004548878444) (lf 1728667) (lf 1728667))) (node (node (lf 7379382255801213173892) (lf 3342709) (lf 7674728330355460833316) (lf 7379382255801213173892)) (node (lf 15503515783) (lf 7896125277042280857616) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 1144026468960534600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1044936277746974728) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 139651064201240) (lf 1108013064970485830) (lf 44531361898509)) (node (lf 1433647) (lf 7896125281440327368728) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 85222083526676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315529777) (lf 738668406630514702) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516339626117) (lf 105565196410932) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025317) (lf 1144008873955655710) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 1130511269750145062) (lf 14832803989) (lf 14832803989)) (node (lf 3195139) (lf 8707745989688981749780) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 882806686598234144) (lf 13221601413)) (node (lf 86441664369572614550798350) (lf 7526983229984559317008) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499741) (lf 1008906384169156660) (lf 499741) (lf 499741)) (node (lf 14832738461) (lf 7231754255613330292744) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3383707) (lf 7674638259462424887334) (lf 42334217805837)) (node (lf 15637880997) (lf 7895909108658213191704) (lf 15637880997) (lf 15637880997)) (node (lf 12101424440460528091144) (lf 137997836353544) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577847527) (lf 9076734907762302648328) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509529617) (lf 954848888547205148) (lf 44533509529617) (lf 44533509529617)) (node (lf 131403519221903) (lf 6641602571436743295004) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730767) (lf 738675561106538518) (lf 16040730767) (lf 16040730767)) (node (lf 13724904574675183108148) (lf 8707610878401625505806) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546404981246148614) (lf 139650191089718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 1144014371513876510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 1130512369932877872) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 1062931982679539734) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 1062963868517138464) (lf 10134560903)) (node (lf 319523) (lf 6715398548333900709904) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 918839889314283574) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 6789077433839769534472) (lf 827459) (lf 827459))) (node (node (lf 112710479093893) (lf 900799095143686160) (lf 1108013063494090800) (lf 112710479093893)) (node (lf 11745468587) (lf 1008900884731887640) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 1107970729612066824) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 7231799293808627335180) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 900806791725080606) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 97318524526737) (lf 7527082315773431414812) (lf 97318524526737) (lf 97318524526737)) (node (lf 5436448785) (lf 101158828113947) (lf 5436448785) (lf 5436448785)) (node (lf 17114783927) (lf 7305586274501646270484) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551422750854) (lf 17047224387) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405154423445291032) (lf 1144031963700183070) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101255833) (lf 127555698122808) (lf 15101255833) (lf 15101255833)) (node (lf 3424537) (lf 7305703369191469744150) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 9076734915458884042774) (lf 1597573)) (node (lf 12416393365) (lf 6346364587667236257808) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 1008916279237083180) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287955020955674) (lf 1062958374113345606) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 9731907719) (lf 3514795) (lf 7305703376888051138596) (lf 9731907719)) (node (lf 8412526040113556504708) (lf 900825488254631952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 139651400073288) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8707601867903835865096) (lf 1876069) (lf 1876069))) (node (node (lf 11745239183) (lf 105564056256536) (lf 8707800059272789360708) (lf 11745239183)) (node (lf 130304007577765) (lf 900825488791502872) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 747682759824424974) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718443) (lf 1044936278015410188) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465157) (lf 139649520787500) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579221) (lf 7896161312436369653788) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 891802896575283236) (lf 16309182611) (lf 16309182611)) (node (lf 2056427) (lf 1044925283435839508) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 792724797103849504) (lf 1409392645)) (node (lf 121506572181645) (lf 7379400270195359711248) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 963875885051199534) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 138005085749364) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3309943) (lf 1044943976207532068) (lf 9597722763)) (node (lf 12416508069) (lf 1008923973939544080) (lf 12416508069) (lf 12416508069)) (node (lf 12027736542807803314182) (lf 1144031966518755400) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 7305793433487435923464) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 26940249612303) (lf 878296495806578716) (lf 1108013065641574480) (lf 26940249612303)) (node (lf 61026184060943) (lf 1144031963297529880) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707800064226900869260) (lf 792714901499109396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986913395) (lf 127552878542862) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309074) (lf 963869282075697204) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 7895990176750040891422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 1130517866820010022) (lf 134705007206597) (lf 134705007206597)) (node (lf 3293443) (lf 8707800032884510294036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1062950674377408544) (lf 1105927)) (node (lf 999903581552459926) (lf 1144001176434622480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 139650863104052) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 5534689829625983565832) (lf 17114603743) (lf 17114603743))) (node (node (lf 86321394720907) (lf 734173610343907344) (lf 9076861025044543668262) (lf 86321394720907)) (node (lf 15637815433) (lf 6715326495137909162008) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147973) (lf 792718755695558664) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 8781713103371979554824) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849055752) (lf 123155771580444) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7010555477762724118670) (lf 7527046286976412385308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966907023) (lf 882790749182656534) (lf 14966907023) (lf 14966907023)) (node (lf 1103514964915290292) (lf 7674674275065304383502) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 112163273834572) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107859607) (lf 963875883977457694) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 1062946276330831899) (lf 14430036119) (lf 14430036119)) (node (lf 3162383) (lf 6789140491931134230550) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3440973) (lf 130857453862944) (lf 11208351879)) (node (lf 1466531) (lf 7895990169053459496976) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 139650863120438) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 1044917586049024008) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 954852740864573456) (lf 1044942878038065208) (lf 7526974222789667537028)) (node (lf 1417261) (lf 7895990173451506008088) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 698140415009931276) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564993069) (lf 792710503452639244) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 936845489248239752) (lf 123156242350110) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460909) (lf 7379517370382741323804) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 108862053597216) (lf 15101206733) (lf 15101206733)) (node (lf 140204310421687) (lf 9002686729286012026900) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759301653) (lf 954873083104755784) (lf 31337759301653) (lf 31337759301653)) (node (lf 171527639564312) (lf 1008901985585709100) (lf 171527639564312) (lf 171527639564312)) (node (lf 15101239497) (lf 891820488761327684) (lf 15101239497) (lf 15101239497)) (node (lf 3473693) (lf 7231952421693516349462) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1108013061749260310) (lf 1597575)) (node (lf 237595) (lf 864774701002719248) (lf 237595) (lf 237595)) (node (lf 417835) (lf 1144026467081486380) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1130538759688732742) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432581) (lf 3342691) (lf 9076590807967389319204) (lf 84122371432581)) (node (lf 10846928735012479320070) (lf 123158188392464) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681079912863791333380) (lf 963886881375436884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 8707610875103090622472) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480967) (lf 900827138058944536) (lf 1108013064836268100) (lf 10671480967)) (node (lf 103915460010125) (lf 123158188458008) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 936833944174329870) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 8707800028486463782924) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86321931657363) (lf 900815593925050414) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 139653010391068) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 127554355945508) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310388927) (lf 7674674278363839266836) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 1107976775717404704) (lf 4630683653)) (node (lf 990895282651873420) (lf 1008892088101863440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 1144024268192415790) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 1099008061853302892) (lf 761933) (lf 761933))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 8781587017975575740452) (lf 7453250302387237781643)) (node (lf 15637815463) (lf 6346382606463792283672) (lf 15637815463) (lf 15637815463)) (node (lf 15503909063) (lf 139653010849876) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 9076680864566774104072) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 810733699330375708) (lf 1108015266275442796) (lf 26939175837705)) (node (lf 61027123585063) (lf 6641539521041959993372) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027415751) (lf 891797948303196180) (lf 14027415751) (lf 14027415751)) (node (lf 16577880275) (lf 6789140487533087719438) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 900819991971561526) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 7379508364282998194206) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1071947981182058534) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 9076861015148939018260) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 127556502716448) (lf 4764803079)) (node (lf 18144022470673) (lf 864785696119160848) (lf 18144022470673) (lf 18144022470673)) (node (lf 1564735) (lf 1008916279773954100) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 7231790284410349322248) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 783715955024183312) (lf 1044943977012838448) (lf 112710479093899)) (node (lf 1044931881714614408) (lf 7822131139562495524888) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912455614601) (lf 891797947497889800) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 6051171644292049518604) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015049) (lf 878296495940796446) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450033) (lf 1144008873821437980) (lf 1450033) (lf 1450033)) (node (lf 999913480043151502) (lf 127553751924758) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1684411689229664310) (lf 1062977064938602510) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 100615985488007) (lf 117660630409302) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 7822320294045380313118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 1130537658700693552) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408145) (lf 1044925283570057238) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 1108016358136594464) (lf 13356032135)) (node (lf 10773132750418740527108) (lf 7379508356586416799760) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 869299194305118384) (lf 1008916279908171830) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 738665108095631368) (lf 1876163) (lf 1876163))) (node (node (lf 7527046286980976582788) (lf 139648916652048) (lf 8707755016679445807160) (lf 7527046286980976582788)) (node (lf 59926672416781) (lf 864790094702608408) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679563) (lf 792718755963994124) (lf 1679563) (lf 1679563)) (node (lf 7315497005) (lf 1107962482066194444) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 918839887569453084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 16846225440) (lf 15101206673) (lf 15101206673)) (node (lf 16577896681) (lf 882786895388737556) (lf 16577896681) (lf 16577896681))) (node (node (lf 18143619751945) (lf 139651399090243) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 7527082324569524437036) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843401) (lf 138004280148036) (lf 1843401) (lf 1843401)) (node (lf 3408159) (lf 8707691947592964833302) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 8707745990788493377558) (lf 90119)) (node (lf 84122774184073) (lf 963886874261880899) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 1008906383632285740) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 1130537660042870852) (lf 778333) (lf 778333))) (node (node (lf 40133852274697) (lf 3359063) (lf 7305658340891777351716) (lf 40133852274697)) (node (lf 11611185285) (lf 1144013271062708240) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 1008923976489680950) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 891787497707929608) (lf 1892515) (lf 1892515))) (node (node (lf 81604190059559036492267526) (lf 878287699444989976) (lf 9076861034940148318264) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651596) (lf 1144013271599579160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 127553751842828) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307833233580) (lf 7674584201973245181964) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29138736029715) (lf 900827139401121836) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308936883) (lf 7527172387765978988572) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 138005219033120) (lf 5839167571) (lf 5839167571)) (node (lf 2007273) (lf 1098959680723746836) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1597587) (lf 3506477) (lf 882795691481792544) (lf 1597587)) (node (lf 1269899) (lf 1008889889078575120) (lf 1269899) (lf 1269899)) (node (lf 1548443) (lf 1008905284254859310) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 1098992668690514000) (lf 1826971) (lf 1826971))) (node (node (lf 10268844169) (lf 3539315) (lf 8707691955289546227748) (lf 10268844169)) (node (lf 11745419399) (lf 1008916277358034960) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172896167502018) (lf 17047486656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 7231952413996934955016) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 139648177561624) (lf 9002947965552190685254) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 1008916277894905880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 1130534357884059662) (lf 114912724033677) (lf 114912724033677)) (node (lf 909361) (lf 6051207674188580175886) (lf 909361) (lf 909361))) (node (node (lf 117108525703317) (lf 123158389964846) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 7822194193255813709854) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319301) (lf 1130500274633703462) (lf 134704470319301) (lf 134704470319301)) (node (lf 9408965512754617893054) (lf 7305793440084505690132) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 127555160375328) (lf 13221568645)) (node (lf 86440483642843358226989070) (lf 6715326490739862650896) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 499765) (lf 139653010538542) (lf 499765) (lf 499765)) (node (lf 15101304989) (lf 1108016360619688046) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 3473789) (lf 1099005863434027044) (lf 24740957921293)) (node (lf 11879620745) (lf 7379400274593406222360) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 698140414741495816) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1044949471886704648) (lf 16577798375) (lf 16577798375))) (node (node (lf 26940249612297) (lf 900827138327379996) (lf 26940249612297) (lf 26940249612297)) (node (lf 91277957943850287122169870) (lf 7895918118056491204636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027382927) (lf 1071941933398343700) (lf 14027382927) (lf 14027382927)) (node (lf 7852679221) (lf 9076536752677232869390) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832446984211) (lf 123157517459510) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424767508503) (lf 7527091324072197799966) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104419007622332438) (lf 882802294390292528) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 882787994900365334) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 1062958370958917664) (lf 4764917767)) (node (lf 1297054836638023696) (lf 1008900884195016720) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953575599) (lf 1144030865664933940) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 9002677715489687502856) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479126669) (lf 105564056190992) (lf 9076734929752535203888) (lf 112710479126669)) (node (lf 3154485291) (lf 7379472332187444281368) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 7674512144379207122956) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559501) (lf 105563720015902) (lf 114910844559501) (lf 114910844559501)) (node (lf 1369121227842879504) (lf 1144009973333082140) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1712209) (lf 90170355646496) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 6493929535256949604372) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900690) (lf 15033958467) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 1008922875367424030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150809) (lf 891813891691561016) (lf 14430150809) (lf 14430150809)) (node (lf 3162391) (lf 1044926383081701398) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1044949472826228758) (lf 1138821)) (node (lf 12416393367) (lf 17047486531) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 123158188621868) (lf 12416622745) (lf 12416622745)) (node (lf 778315) (lf 1130517868967493702) (lf 778315) (lf 778315))) (node (node (lf 9740205143286557491204) (lf 3391835) (lf 9076545771971115532324) (lf 9740205143286557491204)) (node (lf 15369281669) (lf 7896026197850478526480) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 954873085050912840) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1098953083653980168) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 783715955561054232) (lf 9002902928456405270596) (lf 9731956875)) (node (lf 95119232770189) (lf 7896026202248525037592) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 1098963530625744908) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307430383788) (lf 8707610877302113878028) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 29139004497941) (lf 123156846370860) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929043885775664726162) (lf 1144024266984456220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 1130500274499485732) (lf 14295916691) (lf 14295916691)) (node (lf 135256306679992) (lf 7231862348601457147924) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 1062939679260966944) (lf 1409359877)) (node (lf 85837127663781805736280084) (lf 6420169578360718196752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 130857454231662) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 3211639) (lf 1044942876695887908) (lf 1138699)) (node (lf 127005875364007) (lf 1144026465202438160) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 7896161336625625464904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 8707691939896383438856) (lf 16443547845) (lf 16443547845))) (node (node (lf 18143082831881) (lf 711654507528044572) (lf 9076861042636729712710) (lf 18143082831881)) (node (lf 26941189349391) (lf 1144026465739309080) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886822541) (lf 137998641659924) (lf 130305886822541) (lf 130305886822541)) (node (lf 663601) (lf 747675606019473422) (lf 663601) (lf 663601))) (node (node (lf 117110136348821) (lf 900818892459933748) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 6641611579735509680158) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 891803996086911014) (lf 16443416773) (lf 16443416773)) (node (lf 3219847) (lf 7674737328758622568468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 891813885987192864) (lf 11074183301)) (node (lf 86441664369572064459407374) (lf 7822131135164449013776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 954868686199095348) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 7674476113383164837896) (lf 6376054815) (lf 6376054815))) (node (node (lf 80999653353768227677749252) (lf 734170311808974864) (lf 8707655927592038826022) (lf 80999653353768227677749252)) (node (lf 15637717129) (lf 1008892088638734360) (lf 15637717129) (lf 15637717129)) (node (lf 1477224663142137864) (lf 738675560167014408) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040911047) (lf 1062977064535949320) (lf 16040911047) (lf 16040911047))) (node (node (lf 82208726765350394861289480) (lf 954870333855924252) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 6715389547731715719196) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 747682760361295894) (lf 16040681671) (lf 16040681671)) (node (lf 16443662517) (lf 6789194530728616263694) (lf 16443662517) (lf 16443662517))) (node (node (lf 84023517546408279848181766) (lf 139651064447030) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730988573316399126) (lf 900825489194156062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967038151) (lf 936845489918836784) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 1107967979624333334) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3457353) (lf 1071971067906097184) (lf 11208302727)) (node (lf 1351843) (lf 864786795630805008) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 954868686333313078) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 7231799291609604079624) (lf 827427) (lf 827427))) (node (node (lf 112711552835717) (lf 900827137522073616) (lf 9076861030542101807152) (lf 112711552835717)) (node (lf 11611234443) (lf 1144008873553002520) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 1130538755527983112) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 7305586270103599759372) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638247921714299016) (lf 918821190502998046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953460911) (lf 7896017197248293535772) (lf 12953460911) (lf 12953460911)) (node (lf 5436416017) (lf 101165472088096) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 7674521155976508391444) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 918844280247222307) (lf 1253401) (lf 1253401)) (node (lf 171527639580724) (lf 139653010407454) (lf 171527639580724) (lf 171527639580724)) (node (lf 1761481) (lf 138004280049720) (lf 1761481) (lf 1761481)) (node (lf 3375389) (lf 7674638250666331865110) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1062977065475473430) (lf 1138823)) (node (lf 12416393353) (lf 6420151563962208682000) (lf 12416393353) (lf 12416393353)) (node (lf 1515673) (lf 1144024268058198060) (lf 1515673) (lf 1515673)) (node (lf 1827037) (lf 1071965573368102982) (lf 1827037) (lf 1827037))) (node (node (lf 10268778631) (lf 3162467) (lf 7674638258362913259556) (lf 10268778631)) (node (lf 1368103) (lf 918839886764146704) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 963882483328925772) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 6494001586253917896712) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 105563317362712) (lf 9002947964452679057476) (lf 96217938911371)) (node (lf 103915728511117) (lf 918839887301017624) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827885064449117683724) (lf 792718756098211854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773485231) (lf 8707691942095406694412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 105564794544174) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1144030864054321180) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 1130512369127571492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 958573) (lf 1044931880505704468) (lf 958573) (lf 958573)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 828753594659684384) (lf 2483134469)) (node (lf 846763051944411276) (lf 7526974222785304559632) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056371) (lf 123158188638254) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 135255500742774) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3342711) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 11208532105) (lf 1144031962760658960) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 139653010751560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1044942874816839688) (lf 1892455) (lf 1892455))) (node (node (lf 44532435656719) (lf 783715955829489692) (lf 9076861048134287851600) (lf 44532435656719)) (node (lf 25841409253391) (lf 139653010358296) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 792718756500865044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103080490516530) (lf 1062927584633028622) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 7822230218758660702340) (lf 139650056871988) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 1008901984646184990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 127554490163238) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 9002947938064399990804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1098979471933243424) (lf 1006706695)) (node (lf 999903581552459918) (lf 6420241635954756255760) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 7527172400960118521908) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 666607513789169672) (lf 15101321375) (lf 15101321375))) (node (node (lf 95117487743115) (lf 774708755769425936) (lf 7674674293757002055728) (lf 95117487743115)) (node (lf 15637880969) (lf 864778000074522648) (lf 15637880969) (lf 15637880969)) (node (lf 110514274869385) (lf 828747552714588168) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 9003074032256896827400) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 123155771842588) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715651750) (lf 7822194192156302082076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040648847) (lf 1130511268676403222) (lf 16040648847) (lf 16040648847)) (node (lf 2023543) (lf 8707691943194918322190) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 116561118781524) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 123158188507166) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650839) (lf 1062946279485440048) (lf 16577650839) (lf 16577650839)) (node (lf 3244303) (lf 7231862349700968775702) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 134155988795424) (lf 13355835527)) (node (lf 1351717) (lf 1008901983706660880) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 7527172402059630149686) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 8707538817509052563464) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 963859940119330832) (lf 8707746009480191049784) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 1008901984243531800) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012041) (lf 85221546655756) (lf 15638012041) (lf 15638012041)) (node (lf 893029) (lf 882782497342226444) (lf 893029) (lf 893029))) (node (node (lf 1204243) (lf 139648916766750) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 7896026204447548293148) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 138001997414432) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323383) (lf 738671705165398036) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 18143619768329) (lf 954873077803057219) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 1144009974406823980) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843413) (lf 936856485035114564) (lf 1843413) (lf 1843413)) (node (lf 3490077) (lf 7305739397988488773654) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 9076861016248450646038) (lf 1204363)) (node (lf 253979) (lf 7379382255796850196496) (lf 253979) (lf 253979)) (node (lf 11584834534455200006170) (lf 1008922876306948140) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 127557308735568) (lf 1810587) (lf 1810587))) (node (node (lf 9731907717) (lf 3285391) (lf 7231952429390097743908) (lf 9731907717)) (node (lf 10847144912193109418018) (lf 139650862809104) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 123159530963028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7674638242969750470664) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222791) (lf 918823944382414872) (lf 9003074065242245660740) (lf 11745222791)) (node (lf 130303739076749) (lf 139650862874648) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 127553751859214) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 1108013061078171660) (lf 909421) (lf 909421))) (node (node (lf 99516071190675) (lf 900815587818102830) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 6420241643651337650206) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 138004279885860) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1148555360443678942) (lf 1044936278552281108) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3178809) (lf 828759092217905184) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 1144000076922978320) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 7896125293534955274286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1108015258624950299) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3375485) (lf 9002947946860493013028) (lf 1155085)) (node (lf 12416508041) (lf 6420169582758764707864) (lf 12416508041) (lf 12416508041)) (node (lf 14430036103) (lf 139653010866262) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 1044943974328483848) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 105564056289308) (lf 1108019664321953908) (lf 44531361882121)) (node (lf 61026049777679) (lf 864778000342958108) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730827) (lf 936833944576983060) (lf 16040730827) (lf 16040730827)) (node (lf 16577880243) (lf 7231862345302922264590) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650343447) (lf 900827140072210486) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796967) (lf 7822230222052832739358) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1098969578946330662) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 738672804677025814) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1062957271447273504) (lf 1543626759)) (node (lf 18144022437905) (lf 7379472327789397770256) (lf 18144022437905) (lf 18144022437905)) (node (lf 4228309039) (lf 1144024268595068980) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 7305577260705321746440) (lf 2089183) (lf 2089183))) (node (node (lf 86321394720901) (lf 878297594512916496) (lf 8707755012281399296048) (lf 86321394720901)) (node (lf 1044936279761125512) (lf 7895918115857467949080) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15638012103) (lf 936833943771676680) (lf 15638012103) (lf 15638012103)) (node (lf 1908965) (lf 8707502790911056789516) (lf 1908965) (lf 1908965))) (node (node (lf 114908697059465) (lf 783715955963707422) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365777) (lf 6641611578635998052380) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071971074081079438) (lf 138004279771158) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1684411689229533238) (lf 1108013061212389390) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 118208171532423) (lf 117660629778499) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 7896107270340352737310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1107982275759226928) (lf 135804116066455) (lf 135804116066455)) (node (lf 3457297) (lf 8707601875600417259542) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 1108019656671526944) (lf 7305658333200028598407)) (node (lf 10773348923200854310916) (lf 7527082309176361648144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624304824) (lf 1144024268729286710) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 747672307484590088) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 139647640952848) (lf 1044949475107930168) (lf 1171471)) (node (lf 33538124849165) (lf 7379508360984463310872) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925323) (lf 828747552983023628) (lf 1925323) (lf 1925323)) (node (lf 7315497005) (lf 6493992581253686394892) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 954868684588482588) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 129752774836256) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023669) (lf 891794094777696276) (lf 2023669) (lf 2023669))) (node (node (lf 31338296188949) (lf 139651400097864) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953526455) (lf 7822230229749414133804) (lf 12953526455) (lf 12953526455)) (node (lf 15101141145) (lf 1062957274601717828) (lf 15101141145) (lf 15101141145)) (node (lf 3440927) (lf 8781478923887937257494) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286739) (lf 3178789) (lf 7674737329858134196246) (lf 286739)) (node (lf 101715094462613) (lf 139652205142100) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 900825490133680172) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 1107993270875504708) (lf 761931) (lf 761931))) (node (node (lf 9739988966106397196292) (lf 3408215) (lf 7674593222366639472676) (lf 9739988966106397196292)) (node (lf 15369347237) (lf 7379517363785671557136) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 1144031965310795830) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 936823494652723208) (lf 1990891) (lf 1990891))) (node (node (lf 9961376916589078724614) (lf 711652308504789016) (lf 7674737355146901635140) (lf 9961376916589078724614)) (node (lf 90673421238059478307602444) (lf 864791194214252568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 138004279689228) (lf 59928551710733) (lf 59928551710733)) (node (lf 1067481769849749676) (lf 1044925282898968588) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004465171) (lf 918828892922937388) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 7822320292945868685340) (lf 12282388627) (lf 12282388627)) (node (lf 7718232147) (lf 747687708499165220) (lf 7718232147) (lf 7718232147)) (node (lf 16443580601) (lf 1107966880112705556) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 891802890870751264) (lf 7158066364012550996100)) (node (lf 1286173) (lf 1143997877899690000) (lf 1286173) (lf 1286173)) (node (lf 2056381) (lf 1144013273075974190) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 1107999867945271376) (lf 1728715) (lf 1728715))) (node (node (lf 13490069641) (lf 3178869) (lf 9076626836764408348708) (lf 13490069641)) (node (lf 12282290311) (lf 1144024266179149840) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 7305739390291907379208) (lf 16443613413) (lf 16443613413))) (node (node (lf 18143082831885) (lf 139648916717592) (lf 9076734941847163109446) (lf 18143082831885)) (node (lf 8707709974640019669132) (lf 1144024266716020760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 1098963530759962638) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 6493929531958414721038) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516071190661) (lf 139649655005230) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 7895981169550786134046) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 1130504672680280102) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 1062946276330831904) (lf 10000375941)) (node (lf 86441664234464075638292494) (lf 864777999537651728) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4094009373) (lf 864791196093300788) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 630578716770140168) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143965709) (lf 3506557) (lf 1108013062688784420) (lf 42333143965709)) (node (lf 15637815461) (lf 7526974227183351070744) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453641) (lf 1130485978969063432) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 8707800026287440527368) (lf 15638257863) (lf 15638257863))) (node (node (lf 44532435656713) (lf 918820090991370268) (lf 44532435656713) (lf 44532435656713)) (node (lf 91277957943850287122137102) (lf 1008893188418813980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845521) (lf 85222217744406) (lf 16040845521) (lf 16040845521)) (node (lf 7852564533) (lf 6494001589552452780046) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447049751) (lf 123158390030390) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 7822239229252087496734) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134471) (lf 1130511270421233712) (lf 14430134471) (lf 14430134471)) (node (lf 3260681) (lf 891795194289324054) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 1107994367903711264) (lf 4765048839)) (node (lf 1297054836503805968) (lf 1144008873016131600) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12953575583) (lf 139653010587700) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 675614713043927048) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552868493) (lf 105562780491792) (lf 1062977067220303920) (lf 112711552868493)) (node (lf 3154468875) (lf 7527046284777389129752) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 1071941932593037320) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 8707529812508821061644) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559497) (lf 107215269904414) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879702701) (lf 864790094971043868) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 91269867290656) (lf 5436448841) (lf 5436448841)) (node (lf 17114783975) (lf 6789077440436839301140) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 15033983168) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 1144030864188538910) (lf 1515577) (lf 1515577)) (node (lf 15101255881) (lf 1130512370469748792) (lf 15101255881) (lf 15101255881)) (node (lf 3277079) (lf 6789194535126662774806) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8707800033984021921814) (lf 1204357)) (node (lf 101715094446217) (lf 5756068777307456864272) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 7527172396562072010796) (lf 12953526425) (lf 12953526425)) (node (lf 680011) (lf 127556637646918) (lf 680011) (lf 680011))) (node (node (lf 9740205143287027277830) (lf 3440987) (lf 6789194542823244169252) (lf 9740205143287027277830)) (node (lf 99517413499013) (lf 1008906381753237520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 963880284305670216) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1107960283042938888) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 783709902542848024) (lf 9076689904751377694788) (lf 9731956871)) (node (lf 103915728511141) (lf 1008906382290108440) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 85221680873486) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 7674638245168773726220) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 123156845584428) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 7822338307344378200092) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 2089211) (lf 7305649324896429572116) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 1098968476816801824) (lf 2483101701)) (node (lf 85837127663781805736280076) (lf 6641530507245635469328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056383) (lf 1008906383766503470) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 138004683096174) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3252619) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 7896161305839299887120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1144030867007111240) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9002839845076273135624) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175854089) (lf 878288799225069596) (lf 1062977069367787600) (lf 26939175854089)) (node (lf 26941189316623) (lf 1144030863785885720) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 738675560972320788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657385143260282928) (lf 792711602964267022) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 6641530511650192507012) (lf 954862087988478004) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 7379481342685233922078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 1130512369261789222) (lf 14295802005) (lf 14295802005)) (node (lf 3227907) (lf 1044943975133790228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 936849882931986464) (lf 13221666949)) (node (lf 855771350710796430) (lf 7895918111459421437968) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 963875885453852724) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 8707493781512778776584) (lf 15101321431) (lf 15101321431))) (node (node (lf 81000833945388945089052676) (lf 734172510832263184) (lf 1062977066549215270) (lf 81000833945388945089052676)) (node (lf 12416589961) (lf 1144000077459849240) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614661) (lf 747682759421771784) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1099005861554978824) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907429036952849072140) (lf 963856087936163868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131404458746023) (lf 864785696924467228) (lf 131404458746023) (lf 131404458746023)) (node (lf 13624729743) (lf 792718756635082774) (lf 13624729743) (lf 13624729743)) (node (lf 16443547829) (lf 1044931880103051278) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421443301523) (lf 109964250579016) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669491) (lf 918839887703670814) (lf 135802102669491) (lf 135802102669491)) (node (lf 14967038103) (lf 127555161251888) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 6125057705276382412822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 1107999865461932064) (lf 13355786375)) (node (lf 1368227) (lf 7527055287578597376016) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 963875885588070454) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 7305586267904576503816) (lf 942183) (lf 942183))) (node (node (lf 112711552966797) (lf 918813493921603600) (lf 7305793459875714990136) (lf 112711552966797)) (node (lf 15772000427) (lf 864786796167675928) (lf 15772000427) (lf 15772000427)) (node (lf 15638077641) (lf 698136016963354636) (lf 15638077641) (lf 15638077641)) (node (lf 9224444023324234301610) (lf 7674521151578461880332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248256140) (lf 918841536971112478) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879702673) (lf 1008905283046899740) (lf 11879702673) (lf 11879702673)) (node (lf 1513254010118275088) (lf 107762541953056) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577650871) (lf 1044917586854330388) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768341) (lf 918844280247222339) (lf 18143619768341) (lf 18143619768341)) (node (lf 1405154423445291032) (lf 864786797509853228) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 14430052505) (lf 1062950677531951160) (lf 14430052505) (lf 14430052505)) (node (lf 3391773) (lf 1044931880639922198) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1071984264730230806) (lf 1204359)) (node (lf 828746454143238280) (lf 6641512492847125954576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 7896125292435443646508) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1098987171132375110) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 3195235) (lf 1044931881579446308) (lf 110511187370119)) (node (lf 30239724199943) (lf 954868683783176208) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 123158994092108) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 107215269855256) (lf 9076734940747651481668) (lf 10671480971)) (node (lf 130304812916909) (lf 954868684320047128) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 882790748645785614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 7674737324360576057356) (lf 17114718439) (lf 17114718439))) (node (node (lf 83417800140907063963435012) (lf 107215270035502) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412517) (lf 1008923974744850460) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 936838892849070116) (lf 1744981) (lf 1744981)) (node (lf 958557) (lf 7231952420594004721684) (lf 958557) (lf 958557)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 891803990382395424) (lf 4630618117)) (node (lf 990878240020267148) (lf 7822122127965194256400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 139650863054894) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 138005219967094) (lf 761941) (lf 761941))) (node (node (lf 11476787339) (lf 3449251) (lf 1044949473765752868) (lf 11476787339)) (node (lf 15637733541) (lf 139653010292752) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504384708614) (lf 1144031966787190860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 8707745983091911983112) (lf 7986864231) (lf 7986864231))) (node (node (lf 44533509398543) (lf 878297595318222876) (lf 1071986469256413292) (lf 44533509398543)) (node (lf 61026049810471) (lf 6346391615862070296604) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 1130500273425743892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1107963581577822222) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 105565331415094) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 1144009973467299870) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 138004279902246) (lf 134704470204565) (lf 134704470204565)) (node (lf 3350935) (lf 1062977065341255700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1107986671322202144) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 6641602564839673528336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 7822320306140008218676) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 6051198663690790535176) (lf 1827031) (lf 1827031))) (node (node (lf 112709673787531) (lf 774698305241579536) (lf 8707691961886615994416) (lf 112709673787531)) (node (lf 828759099600830600) (lf 7379409281792660979736) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399367) (lf 1130504670667014152) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 9076861008551869251592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 139648446259228) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 7895981168451274506268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845455) (lf 936833944711200790) (lf 16040845455) (lf 16040845455)) (node (lf 65428660084791) (lf 1044949472289357838) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615985488019) (lf 116561118134339) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 139650862923806) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1071953478740197424) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260687) (lf 7305649325995941199894) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 135255500439584) (lf 11208417415)) (node (lf 29140078338053) (lf 1144009972527775760) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115557171377) (lf 7822320307239519846454) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925349) (lf 9002686722688942260232) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582794) (lf 123156242235408) (lf 7674737348549831868472) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1144009973064646680) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 738675560435449868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 893005) (lf 936825693675978764) (lf 893005) (lf 893005))) (node (node (lf 1543675923) (lf 139648580476958) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1008906382558543900) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 114359611818016) (lf 15101206729) (lf 15101206729)) (node (lf 140204310192311) (lf 792714901499150356) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31338296188951) (lf 954873085252239432) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416639157) (lf 864790096044785708) (lf 12416639157) (lf 12416639157)) (node (lf 15101239449) (lf 1130517868833275972) (lf 15101239449) (lf 15101239449)) (node (lf 3522845) (lf 7674674279463350894614) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 747687700647411744) (lf 1335435)) (node (lf 1286299) (lf 7526956208386795044880) (lf 1286299) (lf 1286299)) (node (lf 1564861) (lf 1008923975818592300) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 138004280246352) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499205) (lf 3457393) (lf 7305739405685070168100) (lf 110510650499205)) (node (lf 10847144907794593103878) (lf 7527172381168909221904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 139652205379668) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1044931879700398088) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 918841536568459288) (lf 9076861041537218084932) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 7527172385566955733016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 138004279705614) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976913) (lf 9076861010750892507148) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339626131) (lf 900827139535339566) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 864785697058684958) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 1062939682415673380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1148555360443678910) (lf 8707691946493453205524) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9463472261) (lf 3211577) (lf 882802288551657504) (lf 9463472261)) (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1144030865262280750) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 1108015261108060268) (lf 761885) (lf 761885))) (node (node (lf 24740152582155) (lf 3391869) (lf 9076734923155465437220) (lf 24740152582155)) (node (lf 15637880999) (lf 6641530511643681980440) (lf 15637880999) (lf 15637880999)) (node (lf 8486466154191170060422) (lf 698134917183275016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 8707754990291166740488) (lf 7986798631) (lf 7986798631))) (node (node (lf 26940249612301) (lf 105563585798172) (lf 9076870070726705397868) (lf 26940249612301)) (node (lf 91276186993368266130636814) (lf 7379409283991684235292) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027415695) (lf 127553751908372) (lf 14027415695) (lf 14027415695)) (node (lf 16309182643) (lf 7305649321597894688782) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836387863) (lf 918834384642531382) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508531) (lf 1008905283181117470) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856248672326) (lf 1107976778201088038) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 747680004065984534) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3211591) (lf 1107993268392067104) (lf 2617368583)) (node (lf 18143888220177) (lf 7527046280379342618640) (lf 18143888220177) (lf 18143888220177)) (node (lf 4228309023) (lf 7822338320538517733428) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975))) (node (node (lf 95117487743109) (lf 810737552788455440) (lf 9002902917461288992816) (lf 95117487743109)) (node (lf 1044936280432230536) (lf 1008893188150378520) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13490512009) (lf 127553751810056) (lf 13490512009) (lf 13490512009)) (node (lf 1908937) (lf 5534689831825006821388) (lf 1908937) (lf 1908937))) (node (node (lf 114910844559503) (lf 810734798842003486) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288719405) (lf 7822203199355556839452) (lf 3288719405) (lf 3288719405)) (node (lf 1071978771065159822) (lf 1062934734277804054) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13798700558169410289718) (lf 9076861011850404134926) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782210711) (lf 117660831973462) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 1008916278297559070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1130538758212337712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490065) (lf 9002749780780306956310) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3424597) (lf 6494001601647080685604) (lf 1122313)) (node (lf 10773348927598900822020) (lf 7822230214356251344912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115624304816) (lf 7896125297933001785398) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925351) (lf 792708304429383688) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 139651064135696) (lf 8707800052675719594040) (lf 25840603766799)) (node (lf 59926403915789) (lf 7527082313574408159256) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663115) (lf 882790748511567884) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 6789140486433576091660) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 105564660326444) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 963875883843239964) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 130852286480416) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023657) (lf 936830091722489876) (lf 2023657) (lf 2023657))) (node (node (lf 31337759285257) (lf 954875284275494988) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 1008905284120641580) (lf 12416639129) (lf 12416639129)) (node (lf 1843353) (lf 1130533261996294212) (lf 1843353) (lf 1843353)) (node (lf 3473695) (lf 7305793441184017317910) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p32245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15547a0824120514a2e3998785217949fe027927ea51342fc943c6bd24014a1613586c105414a060148031005a4a02941c08f011607c4014803125033e4485585af091a1a8c93fc4e9095547be13581f9078247bc047527d840240a293dc32f053d49e6432926d053d49de3e59275909e219c8fc527388ea198412952718016006c35685ad095549be2d781b086170c54185843ca4db224440d45cf8d0e1c6a2e5c5cf0b9618c2935c331053d476624784d523b149a639b86ad0d21499e0fb9028a4cb1ab42d691daa2bf12348af400380ae072c001808ca4c700bc0158f04a4c31af42de84b4a4bf023492ec8910f910f8e368806f097d0f861f0842907c5496e0f381e5001e0444055525984d60cbc14f810524af205c92ac8af0fa9494e346868124a3174c25f524f801e002c0f0524d8016078a925c26b053e47b4046524984d605dc0f983c10542491e0e588190fcf22743f343b98ed21dac0f243b5877210841da51898ca2199a3acc6730eb2225c45d88ac83d311cc8c441e583d2005c0f252458ed646ca921ce551d1a0e8473d470d89f6156a384c179035d19de38686770e11231646288239142208a920c23702f2458a91fc5610ab202e4090523d966a097c5cd523b85ca0d1291cc6b1052548de2d38630a46b02cc0784255884a107c32a8254a467045c01342af88da11c41575231922609744b1522f8d1e009a916c17903c548ae33a86770e3548a6233847c84fb09a401a82ff04f9489e0bc81b4a44b02cc09052238cae18c2910c0b301e9487e3f7843d0e7a0e3290ec467241945c611091710c61486e13792198da60aba90bc6150c32156290ac4110901484e1b9847e909b1074428884c907722dc41d5211a4222b3412d8adea423097412f8b46a41f2c6c12e8bd4a31711c48c5423b843e08ea906c41108f1482e9058ac304b62b52905c25d04be2cf2904c0b301e5481e112821f01e548162a88630a40709c41768026a403016c42e51ff84d647f61e182a0a3f7006434851f98d8212ce24384b2a3ef18942ad51f5890e019c25a51f3809e06c28f8c26f0d9e1a428f7c2a123db22543e051eb8302172c2ca51e98ca2156a8f3c069237d47962d091daa3c7022c404c80923c322ec3e14831915e20c242ec4870966022c42e88b90f81477e034855a9187230c43fc8b710fd477638c81210ab5476e24684eb23b3011425551d78d221e4439d86308937121424d4ee3806a00f477151d5917221728e9c61d0c5e14c2002c00501a14746134827ca39f01ac0554f0f8272051c0a28f0e9ecf07ec0fa82011ecd47365118a19038e28428e5c073238d47266bc8d3f03f607bc66f806b1ab534a66948cc503de330a694c1fb03ea34a28e3c07b0ab51ce63c88738a38b1f3c40551c389f614c239cc7390c6147061f78813117220f28dfc2eb016e04828dec179036103ee33084750f4503de07b800d01f5074623681d0893f191c24f8530a3771e3c32c87770f4146e610e845f037a09228dbc469236b1e3c3b187a084a7088412945198ca6468a28ac5150c0e14628d1c78f08d21e8a8c6c64d043a09740df82470ddf170c3dc87fc89072c6c12f8b80837313f43c9865d0e261e8c21586ee836706cc00781b88903120c20f84808f5b013c25347ab80121eb43d540b5816a147407a51778f1e1d8c3d0861f0e8141061b491768fd722dc3f5503988e61e9281bc6a309493cb602c805b027204ec7969041206e0aec8314811891e2042796c13b027204f402c8f2d208640e415d90689e5b04e402c8055231a468c79651b388de1e7a2d9c5d1097d16962d285b30c6146c61c083dca35f013c0da51ada33a20fa8d5c39f217946a60bc81e68f4b1e3c3d251a7913a2102796c5451e5946962908630a347151415d8f32a31b04ec09c813d00b601548c64d25891a09b402880268a531aa429484a49153191c31847b58f6a22a22a0c53b0a82175c3184d239a4a348c31851a18d620144254519f912221628cec8bb101120462e984d7097d1ede3db88108177089405d519b8c8613ec2b98530a3330a1401351978a8a150c1ab51958f1e0abc36786d30f49464e13782aea32305e40f0514d8c8a453211cc6490471463e2079182a31b410c79785452081462e32f8221023e09528c2c21f230946263c7865d0e321e8a8c3c26f0daa0aba8c1c44f08f91f3e45787ce906b087c8c147e3913a1f8a3dfc7bf1069222645d8854910b232c4424821918220823dcc7b911114616325918388a208ea8c0c36d08f545fe42c8891101d453e325914ea2fb20cc45b87f08f3f1e3c3cf517b8dca1c128bcc833116e230a44fd14b118d1eee3dd889ea2ef113c23c5175881e11e23f7c27104e610f23efc8c10fdd1ef63de87dea2e70a0c229831ea2e30604129516f8922124c318516d8b0a170a8b5c0ed051e0c9a8b4c6f90609459e10d863f0459459622a81a32289458e11d823708aa06d28b0c37f0795074611081d104a5457e35684aaa2bb201c44ac8b910251ea63d488950ce520b6450882c904f232c413515b82f2009a8acc22104a922fe46088be8ff3232c3fc4801912620028abc42107b94556201844d08f1454e22a83b0a2a3114c190514f843e03bc8a6c4570475452e3de87f4a293053c8a3c7ef11821f6a11cc21f034a08e28a2c21f0471450e37784370c61) (ReplayFast.packedGroup 6 0x3d061c781b4903b213c40e4e91815e041a3eac8af0faa041a6ccc4fb0a69210644e884107e5249627d855890fb230443e48bb84de0b7245ac7390c6206042ca45b58b6a48da456c26b067a0a7a24ec48509390a8613582a0912f09ac94b833d24f1204e092808a8fd301dc13783d924311d66135926a8cdf1b9438145dd8e3240e2003d0b70f16001a2d3d1ed010d168e40e8673109e226a2b0c0790b4d154e2d186308a57154c31843d1891e01e42ee84be812f018c9244007a142001c8438561216e1b1c04b84c1091e0f4403784bf250616ec2d985a7217e3f6435f80630f0a4a3c85e43d1800e421c85085611d220f4403c8fd9078207e429590bf00b2204c048452b8efe42da1e8ce91000e421c85090b70ac21b1c2478097098212fc2dd928307a242f40e685b3217d12ae02784ab095216d43f043d1a142001c8438561216e1b1c04b84c1091e12fc94185bb1d2201643bd90bf0122207442788b50cdd073602c92a6800f158485b86c7012e1304247807b097e42843c285f1000e0b047484007a16e158403d85b3217e169c7ec83c5217a1ccc36380970982123c25f85c70cae16ec13783d100ae073485d86b70ebe001c45a90ab109e2bc43f49250800f42ec85e90bf0e6642dc24286990eb2001c34f90b8839b42dc2b0807b0a560f4415d8555212a3d0409781cc8eb342f434c8485217e1ccc85b85610d8e123c6cc90bb0f3a1adc58889250eb21b8434883890e81001e35b86e30ebe22b445a88bb109e225c3f48673000e072a0e6c087039a0fc22b0d0b7251615847c88e9100da421c0358fd9078242c43608053090e42dc3bf8785217e42f42de87330ebe49ec4584f918ac2014c005801b2162025c26090b7098a42ac3c5877f0f0a1a8c57884ab214242fc85e8f91076a17e42f181ff073e20fc58090870b7a01dc7ec483f83fe0e7c7824561a16e1e2c2b047e189f618c22b0d0a1216242dc3bf87850fc220fc748455d8aba18842b0483fa16e1e1485e877f217e46ac41f9086a3571ccc35e8067078602443adc81d109e22d43ad483f858242da3a5c6990b321d2a3f0d0bd217e428404b84c1216e016c262928121561a8c5788f9103fe0e7c3f090951e0a20fc8434f0587864704048483f857642da3f0c1ff07e620fc42088bb113a1f8440c87c70122021c843812f027609bc7a091ab1e0949ee44e8863096d499e08487d391721f4a923c05b03e205dc41ec3c90b7a491c9424813902622e441e83f095e31a8c57851ab891a012c05984ab004e165c2d6817523560662814c6530ccd2bc62d7927e9087232c421841c839b210444e87c6812f42dc0e680970f1601ec843826b00ea3d040378e9100f23f6402990a103f20f04578829b102622e43e0902900012bc603c806f00f6421c74890a100a601d47a08fd900362bc435f90bf0ef642f435d90bb0d8e006419592670ec61b1c38986dd0d21499e38d86e50f2a42e2578d02923dd216656b885915e1025e85b81cd0f16025a62cc26b24f52166238824e812f42c442c806b00da025c84390a11fb20f0427a877f24cd025e0358fd9012e316242cd0b11d224284029885900ee421c940927d24ed2166850848700a63f643bf8785217e42f435e85bd078a49843998858a55f1a7c04752ad8cd212ca955c3c125094aa6108804101554a8e36f80aaa4eb019c93a9284839b073474890b725460b5485086c7091e138425f82c1210e4a0c2d382c1210e42842dd8fd900c61dfc3c290bf217a4a9e35f928f81221ccc3af928f1039499e1f0926716114a8e0e68e91216e0b5495152a5873e285a951d0b121421dfc85f82c1210e019c0489275a4ea2072950cb090efe0f8262cd0a10efe1e142f88211217e42f41da8f910b7a0e7c62c529f891a12aa94cc10924aa2182944c649046d215642a88bb00ce4a223f2c42306a51f2645c87e4839b42dc3e481cc8cdb19b433483c105414a56246804b2531216643288590ebd49de93b808ca4c713ec2af47c98f924a2a048c26b01211f2694a86df0db20aec843826b00b24a84858848f07a212fc941852b011a1f24448881b05421afc94f452b8a56498a941c3c307824a0c85f52a1a52a0aec843805923f22194448881b250a0f0c94fc77f217d0f460fc85a71fb10f3e1e783d1061549467c88d9782ee072a2d3c6c7091e4942295c6c7091e36646cb8029006200b48558f910d46134c25484ab0a56147c25f85a72445494626e9250a53b1a0c3428026a4db121c1e49261250a49b44325029825a40a294dc48f0d3e012c26992998a5a12a22d9c48f0d8a13742d952978d7212ca94ad095028a40a2949c7630d214a463349200a51f213c45a48b39176225c3394859912222ca3dac7b510b14a2642f91f8839b42dc0e69288a3fb09ac02c80918d7e47f2047c6e50e0d00060478001012146a624280310939081e10391a8a51342dc85892810efe4a2293fc48d24fd4a363609200a50717747ec51e18fbe1fea3b0c55502e11d768f088548cdf1d84337875c839b1b1c24784dd097e174c2e88fd9217e015c94187cb0f921f044278891117222d440d87e5039a421c13586bf07920a820e6c6c7091e137425f85d1217e174c7ec81cd078a0afc85041cd839a4a2e3c590a0839b1b1c24784dd097e174c7ec80570ba242fc2dd81f9039a4a2c3af86b72176)) (q (ReplayFast.packedGroup 6 0x3f648e180a5153d033e7748fd71faa4aec05780370a16018406787cd0f9e475442b928892d319a424d41c580de0f8c78290ab07c24aac0e28f251e764afc79c41c587c23f6c02e90ad12d22f745e181c51e0e12140578037100925a694792bf25292016083896925811f5e85287d71e864acc92c47d7a5864b1402e92c909863c047c69025015e08a412081070fae201413152c980ba42a478190271f1e00dc28580af0482033c3e692c78fa6041a962cfd709863f52961c06f1e0a42ac7839089015e09ac02f8fdb215a121401b8f93256205dc08392c1a4aa1eba95fc3c1014a2a1a7efcf631fa60e7c7ef52bb9dd24aec7de52bd8caa09427c7cf03204e08a47c752bb84523d8a95cc05f04d63dd47788fbd02ee00cc05787aaa56f4aac52452b58d5236622dbc5b722bd4a9e03792a6a56701bc78250c5a18a011494bc6a3252d095e33082569b2b364c6ca8630a5633f6c956c241205543160048007014a3d0c7ed8211042a49948528f932056428c1da90c504820e7c52192ab8cbe0942953c4bf0cea4a5e2fc929ea14f0f2485352959f9e090480f528f9fa60904811528b8a16126a944d2ad09354a16007928380d645a292ccf3f09863cf277ec13702563bf2924c6c124fd42969248f2b02563bc2004c06b0012003c05091688c073d0c783812b015e180c77fd25921651f5602f810724aa205c8a690b28c0712fc85586b52112017c15087d5102d002603586031e0a002400382d305820b548408f3b211e427c360832f00be04dc14f9237102e130c92a909d021202bc77f8f910e564292313c6cd097d180e035820b22d206040bc801d01560024940816f0c4e180c15e90a28c073f6416c91891fb2180c200878903ca16e432f91591f221c3420f842b0642451407c4627a2d206040bc84bf215619d436682d90c4e19442af86190ccd189e30184010f12079432f855f0c3213ec3135281859e428a93fc05f065e0a7c92b810aa4fb495c14d525b85a60b0493d5259898642b2004c00900d6496492d82d305823c1493dcf2b204e407c810927980c248da90cd219217949860bc9168a4b301ac92d8009041602ac92c9260a4db1b74935c77f0f0a49a63a086908c4f12a42dc461f8c3e189c2ad417582ea1eaa930cf05000e40840b79027098640947c887292059496e004902aa4b30b4c81540d381a6009a929c65522b1494632284550475492e3228236a49304d40a08edaa4830cf491cc10924ae0a7a91bd0bd0d820cbc90cc867103a0a7a8fcd09711971c9c861400980d6082c8b48025004605fc0c0800911960b0400391eb8e5a425a8e0d0b30986425c8568f910e564302465c3e705b23c142ae86c30dba1dfc3c284810e821a4427e87130ab6194465241978ca21c32004c20b00d602ac8b4817902ea001c16982b906de05841bc88cb0012065c589490f8cbe11d48ac40098012065e0fe8f9280133e4c7a1908921663c1c135805f090e130c1148033015e002485687e324ca065c1cf90c4919745a40bc8175095e12fc35a86cd1f263d0c84488cb1e0e430c0fe826b00be0a8401980af067a205448787aaa32b1cac85a516983c6079c23691638cbe45628a1c25b171542ae36a84be9e0b1b1c25f410182021eaa465d08921660f0c1e890c6916b45bc45a44ab891a12aa460c05f24b122e6038925a916f016492548b1843e4902457c21f22c5225e35c8896914b0164782483d80ce20f2451c26f232922863c99142913b11248b4489b891a42aa0e6c3c3039920fe02c883e9133016462c466d80c619b2449c48d24d12246033926c90ef121c930485180ce4aaa116c21b0459091610e824484970874125428184d20a0213dc26904f509fe134827e845f086c1174231843608c2115c21b045512662428498849b08741264249843a0922123c21d048d0a6e135829a896b121c25a429f84d60a7a14ec26b053912de24384b68fef21443fb484f912621da3e5c84f0f951ece44887b290cb224443247d191221f4243ac8a110e921b6450886c8fbb22843ee486b916e21aa419c8b71065212646088488f6323043d84871918221c2425c8cb109520de4658836911f22744584805913a201243cc8af10f1200e45788028f4f22e43d34735914a1cd2446c8a30e6919ce44d8672911722643394613911e184a425c88b0c2521264468612883b212c20e4847908e1072422c84908391ec6422841c80131ec400447af8f5e00223d3c7a700111ece3d98008a3771a1c38251ab843e4a228d0c061252d461e03c9252a29b019c94243e3891e0f8a157c26f055d42fe136923884fb1a5c13e4493892647aa85ec06723f13b8e01c8ee28f5b12343d6504188ca4102294c48d0a5140de2469036902301e440850bb843e45323a0c7910e810bc613882f08f3b1e3c3ce47a18f1e1e823d1c78f0f4508d610f8234846f087c11b423d843e08f2149c26d0525129e24684a6895b123425644bf891e12fa1c6c27307191656249859484a3088412842578442095a127c221049d12a624684a8894b123425245dd8cba17721e8c6d107a142e623791ba81f71e3c07d50b780f6461a858c48d234142ae29284a8865310040f243238646108c19450a18c32157a84ac0af0211421e00e80f0a073137c24785d107c53f6630a86190ab53e4635492948feb1fd420e88931095) (ReplayFast.packedGroup 6 0xbcc05680f49b3b0cac8c983bb07e207f49308f928abb12bc2ae4d898cfe1c0a2aec6cf0ab92f0e5e18008994f140433b4c798a0621225e1c4df09ea42ca569c46908fd284623391628dd717ec55941c5863219da04cc0090dbe001c8f5800909820b3c04c90892146215c26f90b2813302647a140cfa3aa42f204ccfdb059e002404c80a9014e028c26081c5019e36746cd90b32112428c03090bd112e2b4c93a886721860eec1e1881d03ce0794863829f003a05fc0c086cb0dd5224e33091588dd70cac7ec865f0e1a18c407a86eb061611d438d48598c8614ba0e2c009000e033c26080a9216642240e28f068fab1b9444941c580be02bc09590bd24ea21841dd925503ca08fc08340cf89be00260048fd50fa900263ea82c10012033c0e287d51fb60af442c902b03ee428a42cd2ad14211f5600488590faa07140678f2b0f163ce47928f3b078207dc9504aa38d32127242cc7d51546002406781c525660b5442c8edb17860b54840925b252a07dc5084bc380c248dc42b908e90b30b5495990852126427c1978d931fae409c12081f710b12a8e16987d4943328645ee81bd18f128660e081bf178520f644a82a08fab1f547a147d78b5e4a7a3eac7d7038a033c00487d51dd249ec12090b314224aac5ee81c124ea42223eac7d7038a033c0048007059e3f6c958883d024605843ea4a11964a4af456b47d5a5562b5c5ee81c10faa42040fb901e8fab49d43ea80af1e0520f684e8fcf1f191f5e0038009019e07140378627097e1ad47ed883d059e1f5c09183e321122844958927e9423017484d909920420f2419e8241021520f67ed83e307c24aac9588ad717ba07045e147d780de02ac01f8efd143a2a8c0e081bf204907160e287d71faa3ce23ebc009038a3c940038f43256649645788f2102ee3cfc16a8f3b03e620f47a241c5838a0b040e2806d2156033c0038eff008a02ac15c8007215647040b74603808a147e35184a8838b001c004860314220b4c16a80cf143207140b78ca7013a1f5c6c390851b12420494a901f098607dc84192650d462bc484591e523b612a41da8f890b52147c1cf86310cbe2b423ebc00714220b4c50c82d50c0600243eb909f211e4a3c92447d7800e00243018a1105a6033c50c81c502de329c79e87d720423e44395902c9e7b0f0402e8a1904823cf4085832f2126130c848410ba4fa042a79ec24103ee0f0402e8a1915e23e447b186c110a249fc40c8f8b0fce05dc0e44ca7a58a3f447c8872b1fb9286609a81372041071665382d5038a420410a901e838b329c16a82d3038a49945788f3d076a3e447b186c11f1e08547ba8a19205d3d8e8ca9092838b071410a87d69e7b0b5416986a315e2476c8d58f3d0d823d8c7c7d08f251e49fa7b1c48710a2205495c821583ee090410a4f3da13e409c7c781f7141d329e16a82d31fa64b147e88fbd24ca2bc409b8f631fbe0ed40fe8a168c4318843334a118c06001c84480091fb62844167909720562b4c09b824124fd2b4e36090b29423001c85180091fb6033c1e08ad3142204d48154a119422428a50cc1f3254928467ed902b03ee090450c8ca714212b4e30190a300123f6c1e082d90246058481582410faa02bc78348cb865e48e2301c0070012033c30182cf00de3c1431384bf0d6a2b4c465907e95a70b3c0048007212e4ac4402c13724fd180e0378f0505b20f8c0378f051fb60f849558603252a407c840908d03ee0f145694603900a05841f1806f1e0a3f6c79e92b10c060f048534f3d900a0de40b0806f25560f8c78284bf0d6a3f6c02e83e10cea476c2d7928107820a8440a92b112c22b540fb92b8900b01bc05592a9008a00fc85292c2842b284412784671435033e79e88050012033c10a8fd585823d0a10acf251e723cfc10a88571e753d163bf8f449e7b201406780091faa029410a821103da001c160909d00c23cf47e78f752046407c0bb83c1217a218c3f381cb0b7a1dfc818509d9fae409c84f9085026a09041e090259492329c5434fd5814a001c7ed902b1f9f04d412092b69f1b408c42b901e9e7b001c7de81350bfe2a92780c45122893b6e0308edb1f9d3ba67e7805f1fae3b6e91b8fd0994f11b41274857878249d2402c0cf0012001c03783e31e0a42ac10a92ab1e8602941f092b114922f0c09a8fbd20460f0480f461f950e071c55141c5a13e130c84e40cf800e071400480cf042a187c052800725564b1492c87d7048204d4529865d0e1a159c52547d7a04a130c813461f80de0f8c78290ab0c4e0f847a18fdb21124aac81592b1214604d41e091f902c229120e2c0cf007e071494b8f42846f09bc01341c5838a033c01f9296838b0714004800720563f6c09a824100124aac067803f0bf2129c3868651014a29420e2c0cf007e4a9a067c1ed0012001c8628211042a42943eb81c5019e3b6c79e8f211e56142c1148fd9046e470c5c240cf801243141088215000e42940f687d7038a215c30f8007042242940678ef104824aac52482d302dd187e0038009218a08440f682150fae42940e2880510ae142c0038211100a42940678fd90c3e4aac8e18bd904821e147ba85b9205e16646534805a14a033c02e8f011f1a409485480af02ee00cc12084872556201242bcf07000e4314852800903da084410a87d7038a42b42858007214a))) (q (q (ReplayFast.packedGroup 6 0x2f0e0858ed71ebe2f0c79f90ed1f76042c76b8ee9220a07fc0168f5f00aa021c7ea90c9058e44ea7eac7c7234e042c76b81ff07e70e6c1f94f8f873609ea79fcfbb02163b5c774910503fe0984869802d1ebe0154132812f010e1f0444a8c590d823f521a7c34f1ebd3cee42a849a9dd31e2c89d480d8d623cfa1a7c10b17863b5a17ec69b0742021c404827e84c344ec811880d2276042c76b8f5f1dd243b409780551e76432401782fd0f861f148ce8803067645041a7901d03f2407c1c7839b1f7616c413081b2869f042c76b8f8f069d14e634e8538869f3cec8648f5f04ca1b3c77490ed2276407c1cd8fbb02f201dc0858ed7005e015409782fd0f8e469c40683f10776464c8c881e7069e196c8ac4f3b856e44ea406d13b1ebe3ba487681ed1e76447c15f9105101a407c1cd8af11f753cee89d810b1dae3d7c77490ed025e015479d91412046042c76b803105fa1f0c8ce833b10190986113907904820982811c2bf2209407e0858ed7005e04bc02a8fdf810e210642087c69fbb19743d045bf910e16fa7edc04b094d1f5e26887d68ddb04bc90042f18dda0bc27eac54322593f4e2a191349f9f11bc3d04f438c6205f42ca4813805601544094f3f80a24a7a2e6c5cd0b8e18c20ccc19904fd3cae280849a9c7b16bc3d6426584ca44ea2d4c5a90b4214fc2a486309b3b1a8c272885c916f013c2db485d8096226a406c2b721911d663518efc8a57153c29544ab8d761d62132c26521da1c9489f433b873a3f4a17ec10b1dae022c04381f903fe40747dd856115e244b4262911e84cb44fc0858ed7101a099478f82c705a20aec864910521a61aec17e833b1ebe02bc0929240867713040858ed7067644b403a8f050a8a16ec89a84c9223e2bc42b08d9d1f750cee0858ed700562034262911f15e23eec1cd81ff1e7e3f5217ed13f0576434c0858ed704ca3c7c015880d05fa44d419d8f5f0a8a44b479584aa8bb714042ebc69d093512ae89f86bb0216217476b433b8d7600ac0928f4285fb44fc15d90d30d760b4488282c72192042c76b82651e3e00ac4068e3d1c8238fc09e8fcf1eea22dc04591ef1ebe44b43e187c1203a01d4444919d112a3c147e8829f0542176c2eb854f223e0cdc19d83bd0c621a8c31984ab1f760e6c13d827f05fa1a6c4268fd791921e627eac0870f0a1f0c8a0919d1fa71a6c13f4fcf8982042c76b82651e3e00ac406913f027a022c3e188891fa23f3c88f4fd18d3a4a2a7e7c4d3225a3ef635c88b7805604f4900487987020f7a1f7d1ad07dd20360858ed700b20aec8694199901a06623f1c6bb053d099616891051f7a44fc15d90d30d76042c76b8059058e432401782650fc60a7c19e8f5f0a8a44b443c92768fc7042c76b802f10364974046808710f21f8c896487982163b5c43c84c50096447a3f1c10b1dae15145e18f5e84cb44fc0858ed7226a0b1c16882bb21924414869802f0d76099426084c9098e447c896804b0d462bc494f85611f76165c80e81ff02ee0e6c7a281990fc62062132d13f0576434c35d810b1dae016416390c9005e0b4488291351eea3d7c0ab80b3116e3ef404687c10f8a22544018f45203a01c4090823f20f2051c1324fbd82163e3c76b48b782163b5c19588b71f1f080483c4f8d8116051c83c4f758d7601640988f43867a022c8f6829e9e7f042c76b8f2b827241e2783d2670f813bf626984a8978704b483c487982163b5c26084c7098a3c1a085c10b1e56441227ac20b239d042e5e190ed1e7e434c89d84f50d821aec896913f0ac2155480e85431ebe018c1e09135065e04dc77e810a89eb13d47c690c889eb3d0c89d8f3f21a613d435086a32282447c1ce803d04fe201c44a91d51e8a3dd480e91350ac244b426190bc89eb3d0c89d84f5178643b47c791351eea20548ce8f931e3e00fc0b1889b223e00f47c5827f1f760e3c1ce82112552450400b88789f2700d417b91d09eeb3d0c89d84f5178643b479f90d31e8a40742b0912d00ce31647af815d1ee93e3e5e1872d21d93d0e7c690c90d361a747a14f8d859a44ea7c5c03b1f130e6c13f4f7580ce01ac1058bc321da02ac0148043007e432478f82f723a2201c44a91d5229a0eec45c8f638b7612da7a2c06307820a827a1d11f24ca45027a0c0af0252232a79fc2c122753cf62cf861390fe184a79dc785227519ae2c4922280bb02bc17b803500ba09a40bb8229019a1f343e887a7101e19ac8e84f3990b61edc13f4f2b85aa44ea792c0cf100d3c862cb81b49e0f44d488f86a311353c0e02183229dff10ac19247af8f9e1eba77ec24120f13ba615d913a9db7197c1294d9d812e4072406c7e310192f0e169913a90f316c40da486383461154430c64b228914e601e849d04fe165c7a045338a66186429c48318d82019c19892188dd718542ac45ab86a21b3c8c9456f8546047c0f245538b56154a0e4c17703e6072204cc597071e06ca004c0091faa02622aec46308f5085603091a106664a62004c099057a002209ac6250c5e156a004c0070012157409a82148abb13d481543658d3e19ba10acbc3000e0264036800909820b0415c80a3014e02a427590ad2146425c2ae86eb06ca431c2b782151fb515be1ec87e9231607921b2c0610d7a16f42598fdb10c2218c92a883110f2469c2b785010a163c1c6ce83650212) (ReplayFast.packedGroup 6 0x7640ee8026860f1234248852e83a7196c0e9825286070c1c20b8302a10b111c062822e9d8b444476284c522412cfe26184c91d4d230e31b87490f32230c94b417b82f62cfc8768c91210a1914589825d21222a4a94bc5850b3d43b60bd90eca51f1dac2378fdca4cf15d48e151eb8d5e0a4a281c60f0a0616728d5c7690cb21e828cac1a523551dde22a92668bbb1da42ee41d58eee07528b2c64522c9426e234840498271d241d1417ba32a2cfc0bd91cf251e2a94209909b08a2304c94b91eb187246062329180a3d70d8c22486f908c20b9407f9135103e209c1a2870f23d54a5e05e80c9230a32a294ac4bd0e194a3e2ff9194a51344d41a28827103d4a06232927f88264502202c44d080a11f293ec35f05ca1bec0658304a4f70f4485583dca4eb40541208f5a83ab07541ef5267834608d292dc447203e1d243fb88c92259173e34085cea4b30b947a2524982fa490639d8594a46f113423e51c19086207c1805195a32a114459f91c104ba473c208847d08d22a9a911c645212147e6203847ca3d732d48f2c65d234547068e09194a39f10447f051c188a2104423e8469164d465659f921506f246528d6c76b0f4146568ca825d04b228ca8cacac504b628728adc801105d450e2289082967f2f342088bcd167e12028a0c45108f92cfe5e6836d06f22ebc524914117762f840bd8ba10df211245e6846908fa2f7c2288b3f0bea18fc0628bdb226a0654412914b046145065e6844d179a11f42348be0a27f03948c2513b86da11fa89ac2e506be0c12896c6fd0c761e6288fc4fb0a5d0dae322865306d502ee27f80ba874f1ecc445417b874e05ec5f0511d82260d4a0bdc3a702f62cfc5e6844f08d22b4c1bb847d1492097c2098ad682f70e9c5e683a717be05ec5f0508985060e0c1d743a7a1120e9c8768b12a20b1bdc3cc50ed8bfe32421b5c57b0ccd0436175836b02261c6423983568177043405d50d386ea0a0c16b50c987020eca862c8bd0ff20932861c6a9253d42ce1d190ad8f7e220a854c0e702e5429e3229144a147115c85150a58fee220a851c6451f75427e2098377090105ee2278ad3043e20d4322817b22890e9e1d385ff196a11a48c7509d882611f284dd143154942660d183b2a0570a0c1d84369889e0da4815509788261202848c57b2311423e209908b86e6120279dc18307690f3e33c8f3a874f113c844921506ee287412d8ac5164a087c41a8645228a2c9c0bdc44f0f1e11a4329830b0f4211f439e817b074e0f3c1c6508983da0964844908f2122422a849c4070901422e842908b0c8a3242848c37721222b4c65a509186ee2b4c5c680e31069423e0f6908904ba2a945498651154e11a43d0908d8f0611f2845d089210a3eec5898bcd04ba2a4a844c44f08ae42165bc8b1304b22f32422c65503a10d06422882d0681420e23183fd08f942060c6822ca0ff45e41d1507988620c82817c60d0a2d40b60d69144a057119423f50278c8a3c02812c1c10795408e1bf8842a03f110431a80cb203b06541184fe186f212027e9c8750fe53eee071823a9f270c7c7c6c2ef0e053cee3438702906b191441a4f1f8c8a08ea76bc46307f611f274cc7dd0ffd019676b8e9900ce01947344e999dae3a640318e6e9daf015c02c805b1fc1390634e8f928b6f0814916455789c24aca1f7c33b073a0fba133c6a10d464472132c055025e021a119c1ff1f162024000410b80e2456a04ccf3b22760264132810b1dae390471f85570aa208cc014802f006200b4864911f1f761a942da929e846708cc13280990aaa44b40858ed70a9644d426382671f1908ce13280991e761554896810b1dae152c89a84c70aa2155c133913b1c8238fc3e187c1111246748ea90bd0966434c334826f00e60aec15b82bf21da43248828f93005e0cec8e8827f1e3e4504179839b01663eec02385b7223e126c28080f9046645bc318817d004d3d7e0a480009e7f1b0414f4f3b8dbe44ea796cf930276478a774c669053d099e132809902163b5c02d82668b5701cc2d54aa3811a3cb4000485d88ba19b61a2882d10890fae2b58f3a869f194c3d042678aaa44b2130c5991545072635884e310b9026677491051fa6042c76b8f5f00aa3cfc88f8031069e022c3e2880320f20804133810b1dae08047e98f5f00aa3cfc88f8031069e022c3e391a7039209848698099041240741e083f084cf089c13340999fa6042c76b8f5f00aa3cfc88f8031069e022c3e1919d111207241f5804d21921a7424e809904fd0fae7e9810b1dae3d7c02a8f3f223e00c41a7808b0f8e469c3e1919d1112072413090d30cda0e3c1f5901d02f246f429c8597219212741d6869922810fae0fc83c107d519b67e9810b1dae3d7c02a8f3f223e00c41a7808b0f8222543e188890392098486981b30e12165c80e866d09393f4e132810b1dae3cfc88f84c5225a13247e94fd5815e0a6c08281c30f553d16421881f06093cfe89d8af103912f0e2a1853483933eec0858ed71dd244140ff826121a600b47af8055178644d409880870f8222540e48c5921da44ec0858ed7005a01540ff8131010e1f1c8d382c707e643220e4cf5f02163b5c02a826121a63eec0168ee9220a07fc5e191350262021c080901d0d8244b42b0913a82031f043e488950f8609ac7a283c102ee19c414d81010391)) (q (ReplayFast.packedGroup 6 0x9b42128437063e1a2c5a8c69f0e091f36111822525391b8634f84330c561c8c6eb86e524d51ade33f870a8ce72d446e2802919f610dc21686730d6a1b0c36486c706aa372435b8cd3008216e235bc7cd254919ce5a88dc5090a00a40088013010610cc3158c65009a362c134869d248e375c3c2877f0f1649b46ec8ddd1b821b8439986b706761edc3394fbd898213742778dc91f7a3732632c083248e319294cc2850e0d31965a885b99a6a37142128625085a1874219862b0f0a1e2c6ec85b90f4637041d98599073e31925a8c083086e10940288045009e0c7c5a882371b9a491c3918dd6a48f004400984330c5643b6372926c9e0f1b04263920096a334d466982210d6a1b2436386c51b4637246ee8059248e353c14085bb05ae083492783bb229a206c43284b68f9b08941108123024a048468a4281844610b4219822103c607ac10683dc846f148c33b409b844205ec6b440838106373c6ea87850135027e404808681371e546ec4083846e109421b83250c5e18743948d09257614dc6fe808319c6010c8768f070136027c06684f11c4103360a1850b14bd026e709809b1a420334710850b0986303a066c437085a15e42a580cd06a9061652e8b51018e303a066c2c11c51026e70980431b3e1a7413480411a861214014821f015e04a40308d7d045228ac066809b0f9a1f4455d87a7101e06141404f078e5238a439482370106338c0218d9f084a10dc19292bb1bfa342487680411a86155c7838e210a8a34842e98d5f1afa04fc02e4f078c3a18bc29b850b25312a8e0bd8d7c81071ca411b92bb1bfa342401480831b3e01347148d431bfa04ec55184c50992384c71086c70a8615144088e391a42357c057833300aa3c1c9614aa39bfa350c55187c31112098495fc7851c752a8e09d92c30116357c02d85611c25020e09d8e41101e49740418e1300b61314045408395463904407919f24ba201c3e9808310263f4495f8d20810704ec26480831c42150c2a28e391a4202bc199810895473904407925d1546099426284c925814aee684802900a2011402790ed1b3e338c6a1813b257638a401492c31abe1584709805b010e07ec6be52c380ae07c404352c19a42384c95fc5451c414aee3e1919d23a23e3c34d8e291bde1e1c71d52b3815e04a406852a1843e2d4c114809d14be050c6bb5299843e2d4c0208043084a10cc05082d515ce0ebc0c68bfa9a1b1e1468651218aaa383a888c49b13431d7404543d387a6493a4bdccff098a33fc68084c90a8a340a49bcd91098a364a34ac059095515e61128221254108de111822512f608dc1368d250d2a009c2bc893705f64aea49bc61d0c5e14dc21b821f085a342471c929906aa36e419889a1019624da2bcc425086e0c9411b8225044609b4013867b052610b48aa8980846f25ec2128437064a088c216822522424acc87692a7046e0d5413780270af24aec28792c28af334248888d9e846f43b4111822512f24afc11b8e391b3e0cc46dc826f2222009a11bc979254e18bc1118625044a143428792c10af2388c2ac8331091e08dc6d852c18c5e088c3128225257209bc013848f0ac515e61118225044204842bc92c3004e19f425492c0a5871234960c7211c014afe68492bb8e42342a876d2bb21da3422959d12112f6109421b83250c5e088c216861d044a14d429b848d004e09bc1aa8bc3257225e495d92b31a114aee17b82fb1b3d4ae695c8333065e36ea95cc62f0c4a18743158d130662348a5e1c22504422f0a890c97b084a10dc192862f044610b430e82250442375467d8dd71b16448417f85350a6e1234013826f06aa368c4bc833d1a2a2f0e2ba812092f7109421b83250c5e088c30e822512f6375467d86951b160bfc89085350a6e1234013826f0cfa368c5e1827d1b92201c3608067112a0a7c11089590a9615d468a80ff11a944866c582ff04460894953850d0a1e37346e2848d004e09bc33e84a909ce139416d469599f637542128437064a18bc111821f0c3a08941368d25004e14dc6e2848f0a1e1a5401b8dc91312252406288f1256e27c424d80a710b6334c3e59120a56f13146e782cd19a54ace67c8cef19ee0cbc17c897892f71ca44bd52b1a3da022a953c223044a261c4c4802692f7109421b832512f6088c1128db9254e009c136867d256237f45e18e130d8234241368d9f05ee087c49880350cfa4acc4c384a9018e130446a9201014e338a959cd0904da367c17b862f0c3a14d42ba854b11aa04a46904bc38c5e18749598bc309514ace26a84d305b54ac62128437064a36e41368d9f1a120bdc317861d092a390429b8807130e22542858e21255b4ab42a18e12a55b1b0403392aca54f109421b832512f636e4684862f0c3a123424785371bfa384c01b86c100ce4a9c6cf82f70d3a26248e8850b100e388444a92ad98b2152c69052a79b72123c70986c1091a37f401b8e29059a338c09d92a5898a4802950c15d024125ee111822504de009c4bd8d092222367c94cc2b71c514446714848d1bfa1a7401b848f1c260b0467184c52221448602d808a92f71874317848d0a6e25ec30e862f091a14dc17c86f71311444602d8f2c92f712344bd82fb1312143c6c882b71bf125ee67b82b71a0925e6111822512f625e401350ed85f233da123c1bf048d105e065822e83bb) (q (ReplayFast.packedGroup 6 0x9c0268d3f03121f0c045418991121eac0c484988113341466f8e1d1c1e4b2c46b805b098e00ac3178223043e1874112897b1b3609b4692853109ee37e45c28c0f13e2009c026828f1a7e31540c6819501121d7424c497b80b6131c015883c91af016c263802b044608942858df91a4a366c41ed2911e5905b611b867312f638740b687271c5905b6339823712f6337c70e8d05044a088c247883d04de009c01480830c5e18740b685311bf21ebc6cd86e50d564a623d7c4c9258905b604186e512f634141128223091e20f41378027046e19cc21b84250d52349418f8d9b04d20bdc385804f1a7e337c9658d050052087c28084a10aaa05b468e8a611456235c02a80af256606243d7497b907a020c21b84250d3e25ec37282b7063e1c124bdc83d057e20f467b8cff046e1894317855f12f618742988673084a10b43d1847b1c4a337466c850b1931389621686250f4618bc2af86d5259635148c98113153925ee4bd8cbe99ff1b7c67f4dbd863e19da67fc2370ce62f0c41e82b70ce608dc41e90ab086e109418f856125961894317855f044205ec6de8cff19e936f6216843314ba044c686d0b70ede0f7a67fc2f7000e1c9c6d04cf78ce608dc41e8425086e08941118d25063e2f0c965848f04de009c027802919fe33dc678856119e6015c0f882fd1a1933fe312862f0abe0894111848f04de009c0278d25005233fc0038d3d0ac2355c02b81f105fa1e147124cff99fe353685b82bf1a8b10b421985b30ac20f7a67fc4d3215608941118d2502261c9c6d08d4505ee17c45094bc399fe337241ec2370ce620f466e8cff107a32fc339823719ba050c5e1848f259e4b948e94cff8e4e339a41ec673046e4b2c5e180830d3e18bc30e883d19f2016467f8d4d0a6224dc04587c1112a12ac3378d0a9a9b33fc41e8cf900b219cc11b92cb0446089469292e525b2342c698c08b23da12aa67fc83d19f208dc681867325962f0c1118225099233fc69292e515e2158496c8d0b19e233cc0f885a6907b19cc11b92cb1786123c111822500564b84692883d1b0e2bc42b08d311a9a015c0f882fd0f0a36f241ec673046e4b2c2478bc325c24b94015805925aa35142d98561010e39146b187c10d7e0f2441e52e5884a10dc11282231a4a0c7c11b8673085a15540b6835305ae10447214d4595e215846a281f11ac54b5621b8225046e18bc312842d04421c3c96a52e1846e18bc21b8625085a187411282210a624b3c96ac35525aa157a96ec7271be9169e02c85a709554b3e041869f086e088c21282250dca1c1c18f828504da009a964c5611a994b16720917f1fa12f0e11b8673044608946828cdf1c3a36d45e187271c5a016409d802b0a16132404587c30f82222444a849b0cd2226496246998a8a347211bc2370ce61a643928e2c8427088c10f804d0752084c0d74e1789c64b3a5e1cdf91a4a0b6a11bcbc3086e1a642128237063e385c971519999f236ec6d682151a25385e1368223044a123c8cc4bc3844a088c2128437046e0c7c13680830d3e1a6421682b706aa2f0c14280270d121c0a49bc02b006233fa11bc67325ba4b2434c8083046e4b7470b85710ce610dc216822125c20d541ab82b70a8a0afc97292e70afe24dc0bd8d6519ea0bdc603493792f624dc17b8c0ca5d335bc2628d72a5cf151415b8573152625ec49b82f714c94b96212842d08f14b869708425085a4832971c62f0c4a158a970ce17178619cc0b48e4394da0d7c52d4e178cee020a693ce171c8646846934d8f8d72480267eccfd1bca37846c7805b0d3a3cb296fc05f11954b7634c8ce70e4a19ca8e2d1c501a1381e8ae829e8d33020c372869916a2381a96cc02f005633da703c0830d324aec3398d0519be37e40158e071b36390434e880f24ba3864796881300b64b7270cc4c525b1381e3728e070d56386404752dd9c1e4b162aa8d1c9c3308842b892da8d33020c3398437084a0c7c70c92c51a0a1b947038698a5b705ec6bc52d98a86383a34cc225044634946fc86ab0a86383c09d802b0d324a1c71a46998a86383c02d813b00561b943be8e310d321c0c2809110a58b109421b831f0efe020c3728625085a1e8436182b7086e10b438d854b06a5386604186e5084a10dc18f8e0719be1b7c11092c49c0f08941118d2504da109421684330c56150c7038cdf0d860adc165877f24da333c66a83dd08f64b5c6754e0784da109421684330c56381c2628e0f0d860adc165877f24da36b46f283dd08f64b5c70c4e0784da109421684330c5637e436182b705961dfc9368da91bc20f7423d8e0725af0f0c4dc52d582e60482969c0cb14a94b463e18086a5771aa495d52cf8b5a1292966d22f1aa54b2e0a4813b1a054b260a2813b19e94b160bd8cc8a58318bc3128558842b02bc0948214a577148c0474dbfa5761b3c3658dbea57739143698dbaa56f09b413782d8897312e40bd52a59b8a373494ec6a918c919ce3398dcea45f088c11085d303c51a3611182250d1a48ba935c6a909c6319629184a8937b020c317861d091a19ec34485310e0519ce041862f04461874112867318ca009c24689bd0a621a246ecc69f0e0526f611282230ce631940138083091e37242468dc50d121a7c21b8425085a10cc277877f0f1637746e08705063e0adc95b8da307ba0f0c4de4c658106) (ReplayFast.packedGroup 6 0x1a468a40a3828a04fc0998cbf00d233ba04ec0891ad233d4094813b1a1e01a46644089813a022427880830112027421b8425085a028c273831f050e0a1437f826d05921f3434686910ce611e42bc46738112109421b84e7063e0b3446e867289cf028c0418089013a19cc111822509ce09b43558043059a0a4c01388d911bb341409f8d7891b310b48aa85798aea23a2273c0a3011202743398425043e10b427388dd027e236417b85750af20104697822908fe28c22bcc67305ee15e448580888af3022404e8437085a15e42a583550582366a485c13f1a22087c11092a909ea34bc6a58229048228a246cc223043e0894110890b0446087c112822111aa28fc51588d9004e09640508a1291bb020c044809d019a35bc3398089013a028c2738501086e10b401b8d6505ee390440587cf25662372498c03d0d3a2d4472048dd9a1e15e42a58355058235e2273ccf5013a022433988dd0af233bc498813309cd24c604e8575014523760448437085a23744bc835491bb022404e8437085a152c4bc835289cf022404e8673084a10b42bc8cef09ce0cbc67c82bd11b711e472144e78446087c112822111ba28b452088db04b2009c0508a148147020c21284370112028c0218dbc8147088c11280a3046f19ec33e80268147020c0448437044610941128237004e1a2405182cd19ed028e1128223046e009c34480830e0e139c1128223046e009c044809d0ce610dc212831f056a123c6da8e0f0d82019c051854b1e823472051c48f0c5e10dc312842d0145139e1128223046e009c3448083011210dc2128707063e0b346824237810610dc212826d0d1633da066c6a9008a139c63240a386aa15e42b1409d8112028c13789bd019a340c04189310dca18bc30e85310ce610dc1118425044a0af415a831f046e0274013867b0e0d02760038de9084a087c2198041013a34f41d792a107362d2c0638a56819b18bc30e8089014609bc4de85310ce610dc1118425044a2a7c16082b5063e33fc2478027013a03346fc4cff9bf2366c707850b006e0bdc34e91d109862d468bf849a953f0224051897985823412498c9311a0a19cc04480a304de26f449882b51c3a109421b831f0c5e187429886250ab20ad413789bd044608942478027013a25e4066ccff019925e696e8e0092b7123c2ac493181120b0405142379a060bdc003420f8322230a0c4c18f1a55028e0448673086e10942168225044208dc18f820f0312028c1aa92c10242123c0918223043e08941108931013a009c4ae8935014a243412c8b5119e924c654f89788147083c051895b2241062610780a30ce638944ad820f0ce602240c48237084a10dc18f8221044a0cac0908d3b1aee18bc30e92910662361c17b89310a6239146d452918c5e18746d082f7126214c47008e458a1602749534e25a24236d41988e2c9aef33e41988d0a926326f405289309a77359c1988d7e841f109421b8237063e19cc041820f2572235c4becd1d065e36d24accd87065e3442107c437084a08dc18f8083041e19f43458704841f06243398959028610b421b83530146109411b831f0112020c31782230c3a08944de8531041e009c4be8a9f19ff0bdc6cd4a9f813a29524bec62f0c4a25f24dec223044a1234022802692fb4abc2af4959886e028c2128237063e0224041862f0446189430e82251a02123c2af8959004e011429892af1a0925660c4842d086e0d4c3398cf919de04dc197816f11b5028e4de84af084a10dc11b831f0312022433980830c5e18744ac92c112b625f429880a31307130c6fc40a38286087c4c180a3013a28ce54f8a33019629724c1c143044608944c1802692fb050c1118225008a009c4be89839306366c17b80a711a9260e110817b13062d4617b8d6492fb109421984c12186366c2d685af05ee38c469f83b7074225f24adc0830dca109421b8237063e2d424acc4af0c5e189468288d70ab108de11282231a4a18bc30e85310112020c112822304da010c01386890d561c0a107c48f0112109410f842d044234046f9850b129225bc6b9822904b234ec48f89d3041e11e20c4c0890446089411b8e0b091e0624499c26d0086009a0c4c189126635da0c4c2371c16340c339883d1a3604a40c4483d886e10b41128221024215541aa42379a0619cc11b813f1aed08de11b80891aee20f4499cd03011219cc21b8223084a087c1128221063e001c17b890b813a0294498802712b624cc12c890a9263087c1108959126209644844cf7863e1c1a11bcdb101120894110818902420cac11b883d859a387211bc6c100ce340c0448673086e088c2128225063e001c17b88d511b20a7c0138815008a46747208df4831336c468180890ce610dc1118425085a08941a98d1b065e237446d802700860c7c00382f714a905b625792c0813f027c7c74089846e062466e816d1c16016c4f686732596340c044862f0c4a156467b928d1b620adc41e800699ef08dc0b681891c1633743398089010610dc1118425044a131446b8df51a4a0c7a62ad28d1b5127b6111822525b2349449b497b88120b5a46bc69f22f5126604587c311124a4424d41898e5a19ca060c2b71b5902263178223043e18741128d0519be3874707802b2596131c243805b11ae022417b8d9b04da349429884f71bf22e144f689f10182))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc3e187c505e622248ce880301f2127413f80470882350c1ca8191032a062c3d580b102e235f41ad8f450486098a450c437084a087c112803f02c20c8407c485b8aca1874317852f1bfa051c69082671b3e04ac6848671240e0bcc01f8ce30262132402a87af8d3a00f4273d1e323a1051e27381468973381c8e841478256342425c8dd502ae15943d780731b72384c2b284b91baa04ac68481570f5e01a467184c704ce367c01786c12402051c6be47af8c5e1894112822102420d2c2ac44e7825634242b284b91baa055c3388225044201d41b381208973099c6cf812b1a12159431784370446109410f861d044a0d6c19084b90ce2048c0aa8ce31afa00bc27380750f5e03e4013852f04de36e442d890b0aaa357c3468e3890b708840bd84d31c511ebe2738267025634242b28437084a0d6c190867102aa338c6be8221009637f4264817b09ba38a2273c2671b3e04ac6848565086e10941ad83210ce205546718d7d024612e411182250442384c263817b09ce36e41378073004e012c0238dfd09ee350c34e8233057e37ba273c12b1a12159421b8267084a0d6c19084e70ce318bc10f861d044a03dc078804b0a5d139e1338d9f02563424091815519c600bc78344b9843e18741128013060e03e2133c12b1a12159431782230c3a0894136804904ce36e425c84e71a4a009c6fe852f091e481c70981230ce205546718031251919c60958d09044a01242b2862f0446139c1368027091e47da273c4b904ce36e43388e1309ce357c038806b0f5e34846718dd5217a04c443387cb058635f400082011bdd139e33885650c5e18942ad812b1a12012410f822509ce37540ab831101e1139e0348ce3097208840a4885b09ce2a8a42dc00103ea35f2273c2671b7212e427387c123aa216c71444e78ce2014c25c82670256342402485650c5e087c30e8225044214bc90380f902460c446ea87af0126338c6be84e702f60b2c27b47af8ce2384c25c82671b7201c493c8d208ce3014c25c82671b7204ac68480490aca18bc10f861d044a01bc03a807919c634846af81310ce237f4297803101f20c446ea832f011638a43e08895053e0a6c35f83c11c7e1e046f7467180f201d425c82671c52357c6908db9086e10b421984d3058e0b2c6ea83531bde0f6c19783c1185512e61338db90972014c3388ce3098e13244858e131c5237f46af807515e234846a18131005a0b2c96181011bdd19c61668e28897304ac684804904da088c1128d250f5e009a133c223044a099c25c8ce300da19c469287af891e37f42618e128973099c1118225098e13247098dfd00f63492133c5650c5e18948e5812b1a12012413685650c5e088c3128225004e123c2ad812b1a12089402485650c3a18bc1118d250a5e09b4013848f240e08840aa8d7d02f60adc27b412b817a04ac69084b904ce36e403982b10105099e25c826719c604f40958d210aca02f471487af058e020a3d7c059052a01d403882cb09cd12e6714812b1a4202f425c8db9057601cc04444b99b3e1ebc6fe89790d4612341338ce30aca18bc30e80bd0a6a1894219862b0982131c25c84a9206e384c450800b00221b1c2d985ad24d125e61338ce300b200ac09e822101161f048ea8aa310b7134c85e8e128f5f099c671802b027a13243d78fd11baa216c15d87cb1b7224ce02c808a84cf04ac69080bd00d2099a338c223044a24ca095c5650c5e02f40958ce30c4a03f42ad806f04cf020c1698e28825703f42b2862f017a18940958267238e0222133c12b057638a2095cdb900aa04ac05780bd0f4e38e425c881323da099a25cc5650c5e187429a84c1098e13247098e291bfa1a8c77e90370016178c3134267815e04ac02a8db90972357c135802b10261f0c3e08889233a475408290bd065e384c6ea8979054219c435f8e290f5602640bb87811a8637bc13382c71b3d099e2b2862f0c3a02f429a8fd1067637f4133804f1df925e61e083c91bde02643c08e28897336e401580551216204c3e187c11112475485e8e1312f2225415083bb097125e633486bf1c5238fc1e884d3251637f2485c4c71c26158471444b98f8247541118221217a384c03c81eb097235f23d3c33d0d7648e2082c26b0fa6225414f829b020a19c40e187a691bb131c89048d98da212fa465cdcd1c4612ac6d8468d83ea169a339c91304b2258a2bcc223043e49ba273cdb91abe384c6f78e210d82131c8f740a38112028c6608073199e01c46628cdf0af20b2c66a83c1197e334c2738ce305f6109421b8325086610b41ed8479180115e604480a3198201cc66f84e719c632fc03a8cdb199e01c46628ccd05ae09f44038895229a0f243c08cea89cf334c273872519cd139e66f80890667006400d84330c561b0c87640a38112028c66d8079198a334c03d8ccf065e10b407e843706a6139a051c0a319a615e41998ce7090e32fc0578673056e337a339c08900ee331465f8cd300a618bc21b84250c3a10cc18f8ccd05ee19cc661868d19aa0b845788cd90f0a235c67483b119c614dc1ce850f17f51a3615f8cde8ce700d417b826902ee1e9c4038f8f19be0afc66a45798112028c1528089014601dc66284e781fa027411081691992090452040a3999e022466986c1197e02bc04e80531195027604e8089014633ec09c812719a6) (ReplayFast.packedGroup 6 0x2bc15586ab020a006c03f81bb10ee01f471a86cf23e224d419586e50c5e189438d87030ab615c43b987710aea187c083493580ba002c40980530056022c3e087d321290aae08282ab1c1d0a9615283528557022403f82db055601dc04e805325b20174082885501161f048ea87c3233a00646e78d9b1a0a34746ad8e411e5a085443b8df90d3638b471a87d58faa38c242ac0890016383c409c813098e3872409c4c524d637e2267cd1123423682082c08900fe01ec08282da87df1aec255829f067a3452109c4cf1215041603f808900f60b7c03a807900a602746e78d1d1a0a356c6da897d005602bc08287c104264b0c69f40019a36355c6818db1000200ac057832f07dd0006000881310a9242e29190b091431c0c2b8855a913746646d1485b87ee10340f247d780e61f5a2bcc04f0af11ed63da874a90ab33d40fa8cf2900709046ad45b18b6238723ebc22504420d2409047c5843e08844b3825b12811e9e29392068ce305540ad80888b63260c7074243a416286a11bc1b1076d062e1118225046d02c611182250d121a2c01340838cfe1c1202ec05d016238842778e2880bb02c47108083001601746fe818b1a4201a40388ce31abe38a46ce86a315e249c4684929f1a8638ec338802b0b2e05dc0f88d9f03331a6c1d08198831716c46dc805d1bfa020c029800b016238841218d5f00d6338c7148d9d15e249c4684802b024a19c43c5818a8ce32bc46ce8437084a10cc16382cb064a0ecc85f424380ba37f4041800b01623884338824319c600bc0158d9f1a121ac444d42438106024c041867100ba37f400580b11c42090c684809500661f5a338c05d1bfa02c4710867100ba37f40418053016238843d382431a1202bc6be82411006025467187c5258e1f02401c0b11c4201746fe82431a12087c1108a290452350c041800b0af11f1602e8dfd0106014c00588028f4f16c402e8dfd0106002c0588e2101261f143d34803810e4b0c0f687d78af2350a3e2cd9d1136059435882da8f4f020c029809319c635f40fa80870f821f4c1208e911a1119c609182431a12049c6be45b180ba37f4041805301623884039806d00ee34846718d5f1c52367457892711a12350c71d802b024a07c415b82fd1b3d0fbe08287c080bb088455180830016006c02e8ce3098a00c47148e13043201e46dc8d5f0b62367c3c587851bde38ec0fc83c107dd16c604180791abe006c00582191b7201d46908053058e3754259878b1bdd12ce19781f9078209948f6829a80bb020c005806900d6348471482cd1abe02c47108437084a087c112805d1a12058c07882d3064101766cf8d7d0446109410f843300ba350c10881b1035e16c43c583b080bb049c12080b11c42087c110805d045237540b38a288107020c714439594ae032c53e42678d5a385a131d15d23a1090e0258525240d04ae21b8425043e089407980f700920c82041c0b11c42098c0588e21010636746fe8031025637541218d4304ce367c34e83951b720afc6f781ff1f16201c40791d524ba099469085450a96384c71c805b0d7212ca1cac437010604ac21282431a86099c1908d9f1baa02c47108d9d1bfa01641ca867110a6225425592ad1c7119c60588e211b3a37f4018821f0ce2384c26286c12402175c091850101ed19c60588e210a8a15846908d5f025e4b0a259c4c509650e5634e80310f86467413f83a1257d099e0588e211b3a37f40188223044a09b402482b70596009c6dc8def091e01640ff8266848704ac0588e211b3a37f401884370446109410f8225008e090c190826d056e0a0c0138db9035e123c02c81ed04cf384c26292768487087c11280f10aea03e2095c0b11c4236746fe80310442059415d82c705a236e46cf8def00b204ac403880f112a49748cf80911c7e099c1b98367244a34841218d43008e481c2b98d7d025a2a6a121c03103fe090c0464267816238846ce8dfd0062087c07b85010bae090e26285b31c2504ae34e821f044a47447c582f31a86011c07840838162388468480830486384c2a285431a4238e4057812b19c6049402a82bb0f4e36e2121c2211546020c15d8db900ce34241338ce313da13146fe8af10f16090a133c0b102563882131c12b19c5090e11282231a4a062c09c8d7c8317367c6a18def03fe0e54043414790aa175a095c437084a087c11282cd05a602241908163007e03c2058c62f0c4a15940a3855b031604ac68480b1009612340a38d2104ce159421b8223084a087c21682250442086403784d51b72009c3e684bf0cfa4a7c12183211baa0d4c338832f126a25746be85e1014a096457a4243816204ac684804b031613541128223091a01bc013867d253e1f3425f81610bca02aa0c5c12b1a1202c4025848d028e34841338d9f19c600bc0988055031608646dc82431bde098c04583958f861f048ce88951c520cec0488e3b0ef638fa131c2431bde02c4246812b1a12012c0c582191b72338c0a38d2100aa04c41338d9f005e242c7148d5f0d461f5c0fc8d430202021a121c24305a238a20c5c1470315090e0a38267025634242b28437084a0c840b886708433088c112826f00f6009a0c5c6250c5e15942ad40b184ce367c6fe869d007a12142b2861d0c5e14bc0a38d2104d204ac6848219043e089442d81231142338c26480550116)) (q (ReplayFast.packedGroup 6 0x1f402e809b02da017403e84af0112026c110817b00b6027404587c1112a0204014856f05020ccc02d808b0f82475415b84cf0f86467425782bf19fa0cec3c28d26866712bc44d92b91e7d0a0602d809d01161f0444a808900e60a02152d28d24021ae46dd42819afe12ac6b3409b8032006c34f8437085a1b943618691023a1c6c04d854b05490476312842d2369026e3178625023a1c6a040c05d013601f43bf84ef010218bc31285590102372402d805d00520ccc2778dcd00fa13a46e280310dc20a046ee86bd0c3e48041108123026234541a892248503377435e82230442368c4488d4f050216ec2f784b503c2219c1dd881d22991b866ee86e10262345403980711b4622446a746e1a50e377230fc07d09de373402e808919f6006c00c8fbd1bae1b0c370411d823a156a277c07d09de017404dc02901023724199809a8adf139494e43338982131426392a4810315bc04080751a2a123c01482191b46016403e805d0666375c1f7833d102e495430f809d212a33ea30fc48f043201fc10f8225253637142648dcd0b73149c07c84dd8f160c7416b4081891e00a410c807d00ba088c1128089004e02c494d8dc501021372155c501055513766d1842d086616cc2b084dd1bba0f946a783c91375020634f84c91b9a149c381402980fa002c044804b008e02046e28029098a13246e4861f0b7100a604080291b9215be03e82211ad203b626e817a8053002c0448047010234d40248d8b00963714014805d00fa016c2568dc1057e03b42b74699865615c22b7cda3095e375c0e588971a2912b61e981ff24be203a040c05d00fa020425686990ade18bc3128559044213bc0bd87251afd15be0058089008e012c03f862f084a189421682250442130410685270f1611ec33b80df0b02158c2f485ff02424ba42b781451a52286a34cc05d0d3201f2256c4ad0102002c044805d00fa03b40058089009636a46d684c5005236ec0e586b90dda344a34cc00b01da0222256c295095a01f22b8c6c1243112b60058089009201fc1ab43a98396158a106c20d098a1324705420d9be6131c6fa41cb886e10b41aa8089044a088496081590241020603e807f01020a5408240ed8d3e1b9438180ed0e09020603e800b086e10b40e5820d0396020403e800b0112012402383a900b908ce34e823287a71a747c543ab8756285c0c78a2e875706540c88a0e87531b1c005862f084a189421684330b66158426e92470f161e942af83af1a8a42dc0898aa7029234f40038e271aae37a41cd83c51891072e040807d044213740bd8d66820b002c044804906ad020603e800b01120124023807f020a02040e583578f160b5a0e5c07d001602240248047005210dc21681cb041b465c6a641cb899234f400385610f161a746ab8de9258620247c5408189921304782805d0246072c0408d3c8397149c2f485808103020404284c909823c142dd80070b66158434e8e271aae05dc3c58de91f160f1440387c9039504160058089008e012c69c8105041a052409788551be9083600580890092012c6c880471a7201f401485611aa6015c17e87851c0504160f681f1259901f6082807d00ba13047c88dcf00fe087c1128df9098a13247078e1d091e149c10682190ae108362648e1d098a383c01884c1086e10b400580470d32386469f8e2d0a8a34741ab8055041a021c2d387c11b6a1f2436a90ab216e20442dd83bb1b2e356a106c1ed03e248bc6ad41059b9e08346da83d31c1e0ea449a86c102090ea61068db500b201f46e784ad1bf200c403f805d0faa21dc0458d9b0f861aac18e829311120b7c1d483ab1a7e098471843d3841a36d402c807d1b9e12b46fc803100ba087c11283d3001601d43ea88771a3a022c6cd87c30f820c74444889501f23164280896887a7123c03e8223044a0f4c6cd826d0092009a1e9c07d041a36d46e78059095a37e4018869901161f0444a84ab1c5a150c3e1888900fe087c3d785d705e614043b080f6841b01f46e784ad1bf2088446e848f0432011c0248d3f1b361a7434c8233113237ac02b8d5b041a0f4a34cc149025e1a6470e489980fa373c2568df911ba123c10c80491b361a7402388991a7d2376256807f00ba087c11282211c1e23746cd831d009203e429384f725b5237602d84ad1bf221dc0238d3f11ba24d60a28d7891bb1a7402d88998062022c11987c31bd6222413087891c6121de2568df90d3a00c402e821f044a1f5404587af0f860bcc4448f2b01f11f5609181490f4e3872256c05d0446087c112848d0d52012c29684ad01f2481c179831d0246366c01788991b6a09bc10c80271c1e014c0398077011634746ad87c30f8246748ea91d1234221dc34d8e2d1c6a36fc3ea4899805e048c02c808b0f8646748e8869b0b5a38c242ac5451a2d204e097808a8ee304bc68d461f8a8637322b8c0f9063a0b6a155c2f301f10856293852d1be9041e18e80f8820b00a4900407d811201f4039810700ba041442a808900a602746e78d051b6a38b40158d30820f01f42a5808900fa01cc082809d020e383c6828db500564a32083c8dd1c3901f60828e0f0112014c005809d00ba373c6828d1d0056204c04587c1112a01f46ad80771b6a1b0444c407d80ba373c68e8d050112002c40982151c5a1b9404e80530056022c3e087d323aa) (ReplayFast.packedGroup 6 0x1bc26f87cd097e02042f880aa81030004014806f09be123c04e8219044a088c013808900ba03b43e684bf0ba610b4058818b0c5e10dc312815506a6157c0828d791a3a200c040410591ae028e073870281031874110897320521c6a000c00119a6028c02e821f044a337c0408ccd00920c7407c88d70a4e2f0a040c0290002337c02e8cd301021cb466e40818ac233140518425085a10cc11085450a4e1e146608cc90f1619dc8158ce9048211fc66a839d177100a6014800100ba373c66f8e0f013a020407681471af20224682806d00d201ac6da8d1d1ab61b04057824111810206014800119be020402e862f0c4a477c11080891f2216c496d4081805218bc31284c1010213c46e78e0f020a041c6da855b0c5e189433884ef0ab1041e08282250442019c93c8d1d0ce21a64090410580da01a46da92791a390276005803f0111026e0338570810300a40008cde80fb09841d08f3880531b7c00084250c4a10b42198029056e1e1416082bf0efe0ec46748ccd19aa1e8423d839d18a500a602e869f084a1894216861d00521b9404d80890efe1e2c38187a108f6149c3338ca48053000421b842d06aa020403e800b00a600a403492b9020a041c049809d086e109452a82cd063d041e04e8425085a0bcc04982d511b5041602e807d00160004040805300524b04076c1630f4d00a6000805d043e08940518ce7199e3e442558cd900522054293919d01f20bcc18e8ccd018300f434e91d080fb022403e803f020901f602e80891f221a7c00080b10e06149c03e40818c5e189466983a90c5e1894034856280fb072c03e8dc91b9a375c6d18dc51a2a019c261889680fb072c21b842d06aa02241118425044a00a495c803f08fe26544cb80268053336c66e8ce719b2333c261883080030174014800101da01f404081070d3e18bc31280c100e6158a060c4c1011202c4060410789821a7c372809b011203063818f910a4e0832040c05d00fa03b403f80810136235c26e8088810303b4960805d00520004076811d010201f42b78107028e03042628dad0b4e4ba4100878b1bc9051e09187a70139030697181cb00e2030208ece15098a131c700926b1c4503b603e8081091e00a410c80ed011201d402e842d086e0d4c08e92b9013a01fc212842d0f1611ec0b48a6c81db123c014821900fa01fc111822501da01d4013826d06ad03b602e848f0052086403e86c7086e1894216835301da1b9408e871b0b661e82076c62f0c4a157c02e848f0052086403e807f043e08942dc40c19b5235bc700868d1aa50006040802900ba01f421b8223043e10b41128221000215bc08380c1091e086426c854506a605ec2a192b91336009c029807901da149c3d380f902460bcc18e833281db10b421b8353257226644ce809d01161f0c3e088950fa61c9431786250c3a18ac6858dbb1a463f546b140c180ba01f40148001020e15bc0a380811be603b4044809d00a6022c3e08895018201cc6d684ab0a963852060c625028e1874317862b00ba01f401480010ade37cc0768d010102041c04e808900a6022c3e1919d1c8236543e0889502da38541f780c081db017410f82250a4e1e9c0ac80f90246346418e805501da364a000c081028e00043968e0a81db00bc04587c31112087c11287af0556175a000c001010200a403e805d0442123c10c929b0932126c41e8123096a08540768d6e842b123c10c82250446009c13682150062022c3e08895095615541404215842a36a225ac05900ae4b2224dc48f0052086424d805900aa344a24dc42d091e00a410c843706a6020425a82250446126401380b1000201f402e929b0936345c6d4832f0dbe266a24dc26d00fa017494d848f00520864040803101161f0c3e08889112a085426785010bae126c4ac8ee8899f01f46ec805c842b087c1128d87042a0aac3d74499800201f402e929b091e00a410c8081086e10b4029807900ea12d41a9811d09320b2c267803101161f0444a872d1195133e6a98da91c02378435d91ee823b0064363848f0d3e047224cc4b505021c9c6fa88cb00624ac2140c21f044a3684700802f0f5e022c17987c301f222242ed42159b0e36a401789a10bad05b604d8088800300a40408147011202740b680530036382c10c807900ea000208ec6e50e360474348416d8e5a02020a3c07d028e00ac016816d126e2bc4678416d80ba01f40a3802f006205b46c884e91f2105b602e807d0052051c016803100b6020434f8223043e10b4112826d063a0a4c15b82cb01f203c429681231a7236a46f086c124f247bc68b8d5300e235bc8aa80270402082448b4107805e00c410f82250ade24dc6c88527020d051e02d802900fa017410f82250502051c0b6856f0a4e1e9c0ac80f902460bcc18e808b0f82475426787af1a2e4684700416d82da051e14084af0102017403e869f0c4a1b9438187050a02149c29682f3063a039c24c870d09de17bc0a48db1028e08522f7c05b0f5e3152277c22504420d440398120896b05243b8449980b6001c6c8814909310cce6b787af1ac90a9600d91fa8503017403e84af05020a94199869f0dca1c0c2a584e923a50cce34f86e50c5e189445042a580b6027404587c123aa2254040807d054a0ccc90086690d72342c79682b7099d0a9604e808900e60a92140c089095e))) (q (q (ReplayFast.packedGroup 6 0x11e463882830a7230d44f189e7024601b43628b1b03ba2f5449a80ff037a3c8c66981e083bb3b6c39b828308a6334c674865b03ba456239bc28308a6010401f8cd483bb077490188da8d8b14e40368cdb08a611e46388c35024602846778bd5126a03fc79b8f31078a082c791453988a611e44f189e705060b5c16c853918e20e041ee83db0f920ebc3628cd300d61cdc3508041004e1a441128c648a73114c23c8539186933c601f80aa99df278c4f381d48a730a0c16c81230dbe32441b0856d207a40cc82183c30b0241243bd85391332149c8b9411b8816046a675c00d024133362ca863091471c3c8f243a98cba13841d487a28faf20dc3f642ab8c1616220eac65f04a633348ac411b86e630d408d82bb05562f5407f8ca50fae075432e88a300e63cca3ebc373186a0aac5ea811b194a03fc4f189e702462c6c67582a90fae343a675cc3501fe31c40de865d114601cc03b8f228557046c1b9828f994a16243b5899c82370dcc4f189e70506329408d8ceb18e2197427087a30f421c4c15582810dba0b741088b1b17aa06f432e87a107723f2208dc373194a278c4f3828308a61624330811b051e0b74050825322b2334c551428f93c6279c3bd828e823733641418453023533ae1c0876b07b933a603581e699cf00fc18f4ce388d211f266fc2910a59337600781e685530e043e4845318b21d341544cdb80da486a154cc650d221f5415483dc87d71a7401e83ea99b31dac2c44cd5a2e610c41d748778c9221da5a8c19f16a1046e33084750b12094c8ac87690236334c0f3499d8cc211d44ce4cd3870605e41d74ccf87060ec2449c0fb11261c3c07e834496a32a8c8ac42ab96a20aac1da4ccd839e2a8a662c74f05160ed24adcc1f0c9a256a661cd6b0f6131560628ef28e230ba43888344851f11d414787c907063152660c0ff078d32fe2b484970a29321621483ae98cb1e4c177843c98b3114c148874f07610f1e10e87f9104e0f1c42143018df20b941804c559546224a3bac0ef0ee930665a380ff16c5300623a8bc381fa224a5a8c2910e9e0ed23dec14f0f7a2092598c6f10f312b7e5f9880316c526ee4dd8c049547046c919460b83720a0220dc6050c7e092c5a343cd88c2092a0eac38103aa3284326846f186a0d8407f846104961ffc416876b07ba0a541a3870f0f3d06a60d181a91702327431f844b045a1fb43f887f910fe092c305859e82330cfc20d83cc822b046408a428f851e069c1da4a9f85060b72536c2d900da0b8242ac0ff08c221524f6c8230fe526ee4018b76934319840e8499d914601cc449495b980a307c4ad8ba893372cc40e38ade933310c421183b0822b0454013499784a645c40f34983961e32140df8bc892fb18dc3cc47b58f6a00ea4bcc98d13221a424b9c6f9183125a61c1802692bb1d3c3c643c7867e0f1c12247758c9608f23b9c7750ee5256e0e3824892b3451411d804701e924de11d9145008e48822f2c5e5194124d68df922522e5237609e8ef291b702cc8b948d7887a1fbc1778690919712444ad48c1803a079a450c65d0f39085603482149137192c11d8527208522660dd83ca912f198423a87a490ef06b411e47738ee61a4234dc6fd0d352156326824a907b03fc0de82448dc31154370481d838e193412448038c7e4212156c6910faa0ab41ee47d58eca1db4348469b81920c12303c4552289040614182e080c7018c08043eb8ada0faa17ec03905f912ce02c84b28a07181c281461f80b247ba2d9c4fb0c3d086623385b2823b086408e40ed8d3603b20eac46f03a9083e222820e848f193412347d388aa42623e6c44321011f26229902a8f8b00e47c747af806a3f423d3c05f18b11dc622384168ce3194433844ef889613ba270c65d09c1137632184dc8baf00f42eb476180ce3cfa130c079245d00ee01d82608b6f01ac2db46ef889244b2376c4571f751b86324902c8c07119c929423988a208e210cc48f043113b627686028d7b01ec85546b980a242fa0e9c46703a5105e31e84168d3318dc0c7844b04591a363298fce8ce313ec2b9855e8c5f18e484243338c7a0cca30fd2b50a6117be37782488bb710ac20f8375064115c60bd84750ae116e632681bf049116ce1bb847e8b63197c2d3c11122b1162633084750f4115c68ac817a8adf10c42108283064114b6229852c8a73114c20582830a5b41e481544ef8c7e08ba270c7170ece1e7226ec4fb0ae614d226cc5e9192112762b5814e84af11a46488473186211d45e68a9301fe11bc634817b08b6127464582570c6619145bc80c7089608bc3f687f90496091432681bd191e17ac58944cf8ed21e7225ac0732435095e234849d191632442398c3108ea2f3454980ff02f6116c20f82570ad617a4647864d04961ffc3ee814f017a031c11d8b78893b11a464886530c86126e2b98666855f0abc2af4499809e16d486143ef8c9608ea1d4c7130d210cce063822e855f489403a855885571d3434842818ece4a4a12bcc3106c22a4a10ac47504ad08361de833e83970abc129418b9112467429c416d8aae195c27086a323b2180c32385890fc1051e01e869d0939047635184d31dfa01ec94f8f05020f191c27d866a820b01ac0bc820503cd03b61d0827e816301c40f5408180d219c203ec7c511d100a634e803d00f900060148001013a) (ReplayFast.packedGroup 6 0x1b1c34842799a661ec213bd16118e1070e89a89ed082d02fe1558303017e07a45cd40bf96b20d8c37c811b16de11145a3821d12aa254c5b18c1905ca118467f928f16ee0dfc660841d0f6247047a288bd100220a413c8277017e106c1228711067e1e640e183a686070c0c6068a6d05560c0c1a38bf3184230341b08469175203fc08d8bff180a0dfc22f898f1316112c31f821b114646ac4ad8c1f0ff61ffc40087df117e1ec441684ef22ce0b9c17483430186061c14c82970f66161c3a387451115161e3cc86f511161d5c2c3888c868f0c0c9478c2086070aac1a38c1d023626ec62881e9060526ee0f4846910061fb43fc91ab137633f4620881d1769307667f8ca5188a29b61b69214868f4a3c67f8c45194a0fe41a3428f851e1fc241bc74915bd16361f48c70860731c469f8c3485570aac5c08303106d162e2c6858b071920de08d8c50860720dc5368c1d1136303469e83031a8530766388c0d06fe112c40187f11066304c56fc5f9193929b608d8459194a2266110878f08ea198448780fb2356094c32d81e702fe10f405bc34d016d20de66c8ca488330fe424042ab85563364208834717360aac20c88030fe6208c0628cd9188a0d74172889c8833336461042aba31610646028bf308ba046c5ff8b59088618fc2338837184229b42c4898d1322046c5ff87f7119222643cc86f115be1b741554adf8efa41d244cc749113129b611688998bf2307241bc11b17fe0dfc5ac8aeb1a960fa43f68837184216248d58755204a307a20cd18b023610646128cfd16dd1066224918b0822119c4dd837f09020d6c20c8b6317360b9422e86f901f6243c38780fd068a20a441088bf0f62330c1808609073a1e6220cc37f018a200c53687ed0fe62b7c6228837104619842c4889d0606094c3aa8419113126ee6178b7719f626ea1d3c745074d0d1e1b6848086070e741814343868e10641a14d4d864a0b8c3d84c13832a304a6a5c63f1a9508b62218639032a08b26a5c7cd10062baa6a2c2750de20c8240ec45f10390c0e06288030f2a0c0a6a1c6f919f134fe1bf8a6d85ca1124536880299f318fc2258cf909dd34f660680c5170134ee5ea8b1b037a31c269cc18f1ca9337668d8cdd01e934d637385629a4f002c0d84d1b802a002c07a4d098042004c078411b881634240f4811a9a13329408d844d23012fa63a18f3a96a3149c33b489b86c6303236dc1c1037a2fa22c8ce99048913e637c830485e313e429b41db8d561c120ebc1db03ae009a08dc40b023502de05b82f0842b085405543bd8b2218c2157c7fd051f1fac10141eb88de46b208dcd27023607ac68d8d09024630341bd86f9055e1b6c07d84750cc20dec60689e313ce1154325828f22f61a9c35583b503562d42147c4750df2112461a82e51ba6435c14790cd19b246ac638845d07820ef47f891c11e8a09d405e82d7020a08f236dc677208d0abe0f5811b181a1be4091837b1a4e346c68484550cba411c33b864b09f6226c11d85650ada0abc64890450db645ea698c46d07b934be22a81ab076a012411a48c580f2079a182c449060a23143cc4d2783d6329268dcd1b1869218e3778cb883d7342422a8ce303d520f631d910483d7342422a922917da07ac08d8d0908aa3084622847d245233dc231883d01fe0b941ae821d03da048c2248c89037a08347988fc300e248948c8823483d7120459a81230236342422a922903463b5c4318777080a10a41d78289058a03d400a801d03d53496400841c9a4702f48c24d218fa610a420246058c0a1e6268ec2d905c201b48c9483d907a3222308c2e50ddd053674c814c8a2f0c147a288250c22213c28b4d1b86ba303268cc0f71df1342e4f683049a1334246858b809a2f0a541ee4d158d5645ea689c6dd05b9342608d8d0b1a110e9e14c8297074d344603881e09a17046c685844d19c633fa687c04b2469342e2268ce3188925e632e87a30e261c5c4bc4d09986a33f46064cfb86ba0b940628cfa9a0b14242eb4cfd818a0b941b08cfc8ddf112437788c50d35340e07e91629a030ef44214cff98420d845cd82e5018a33f64018cfb8fe6208c44e420d8ff61ffc3d8882d04192b7e5b18bf315be18fc22586f919f31fdc7eb4cf788c22fb267acb9b018a3082536c45d04361fd2181c7f310460c0a0f5c2170be207aa2f7c0d9063229b401343678b0a19342f742eb85d60d9c1904cf3a28e054a677c639031e08b266dc18f252d06a600980250361046e08d81a908ca11cc6524cd388960cca0d4c40b0236334c2348c3508ea2f542378c7113c6279c22d842908a60a0c3e483af0e86060c0d48b1b107a1fec43e8c5909c21d343a8865d0d2232743898637252e1e743b48ca08353060c08d8cd308d230d423a8bd501fe116c0d44cd399a6329266ac44b22cd334e203908a926b0f0c819411b823607a465284072082046a46dc38107b51cde7588e6b07923a5a08dc40b0235085603582148d9315ac28b46c5831e0704729465b84a601c48ac453988a606ac0748234855301ac0f042a78fae0f2a127ce951e8e049478541dd88620c7a08dc11b08a6077429c82a708f230d44f189e70246093c5ea893501fe343c154424f88a611e44f189e704420aa20eec2830a72114c23c8c3503ba0b84364919300e601dc1278bd501fe0d8479741dd88a6)) (q (ReplayFast.packedGroup 6 0xb9422e837f10c60d1430488291056208445f883b06021e641ce83ca8c0b086c38787130c8e218c4d289a30c09218e22e888c8c8f271c4e286058d22168e0ea858b8dba028414682dc8497092c24180be8497092c90880be849702fc302823908d2198412981bb121e03f438886470496168c1d3921484970d8c22480fb0e1e16243aa82e519b2162c1bf845d0cda0d1410d882b159a20ec4c54239994a08e4847824a847325cc61083630df2092c11c8cbb0c6e27b443182e5250231124f6c41313d9218e4318d23060927b611c8cbb0e861d246908c668497092c59a825d17da0a644b9c24b1736096c12f8bed166a119c8c7824b1736097c59a825b17da119c2028c67184233d41b1918b18421be431f8c4505ca0c143a485f91975224e221889292b7462c1bd48938c724072446c2e506fe110433681271e8920be10d821d168d20065ac825b17511ece5c0825b17a91e965bb825b17911dce5df825b16dd1d5e5da825b16c51c4620192368c8f2c0c12f8b6e8c0b2bac12f8b588b472d8c12f8af48b172ddc12f8b0e8abb115c3ba4533818e33cc199451788ce3b6a251c26b0b460a7220dc56d19510ffe83f8314872f192433543939a3633c21a3c6d123ad0cfe0c89296866b0b9422087b08637114490e431789e24aa218ac4450f310c3e33a86ab1a390a9e1f483a2801b003400e81b4849702fc153824b19490ba68bd86e50e89092e208908b017e11441818c2106c62fb408d8c4518ce11241728cf701fe0ba4127824b2286218c65c872319121e5c064837f0a2d0ba605f84510606311467b8c2105ca112408d8c6706c62fb410e86f9228632241bf8d231e89092e37c82e5089208743368345105220bc41088bf10020c0412583970c090b8e3fd87ff0f6220b41be8d17067d0a9e652829988a2119c13bc41108f9093e37b8972817f02fc0f4855c817f256c5c0895b023602fc62840c38a961e8a05fc95b017e09dc20f855d111a2f5461a83610cba030c3d040bf92b6046c62882a704ee157405f895b0cc2107c3d082530fd2243c07e8cd90532107c33087a30e1e1e8410d843f186a0ba46388361192e0dfc22e824f0cd90a6661a83610531093e21f83330fe61f7406389e313ce30d41b0856b093a054c07e83350ec601fc171824e85d3267420f86610f42278c4f3841f0ec60b8c174870107510ba63b189e313ce0c8c14383a885c7105420f831b05b21b741d442a792b6046c6288277017e0c5c187831506b6107c4ad855d186a0ba43ab863f05c631c422e82a685d309dc05f8317062a107c2ae895b186a27b431f8c7108ba0ba4153c6610f421d5415342e993c6279c33087a10ec6243c3d1854b07520754251853285c7325c06386f719f23c2420a839d1e2909de4ad827717010a6633084750cb6094c8d581e702f20d1c58d427792b6046c628844304ee1c444ad82770aba046c62884750886325c19987f30fba031c61a8bc3093909de08d895b18a230d414c855d017e106c5ea80ff07fe18fc13b858b023631442308c7106fe0b8c64e83930ff60ba21c9c7df0725162e1d28c3487ff18fc61a8bd508c2046c62890b9194221543fd87df0f9a0e4c58d83ff0ee5106e4ad82990aba02fc600811b18a23364638837f186a1174171858b19390e961b0841a85c718fc221821b0e9208b40ca87ed0fe21fdc421883311920b8c1d2458b99b2191c07d870f186a31c422e811b18a20dfc33084750442110c10d878f06c2162c336477386c240f2388cc3517aa325c07f80c70666451c24e45e5803e0064090458788de19743b987130f490a664ad8b8112b6046c628888d12b61c4414c8c3485d321542f2429997aa03fc31f827705321fec3ef822d15bd0a6642a82978be2328213bcbd518e2117c69d8b1b048a47843e640c381fe31c422f837f13ca278431f844b04361d543b48ca110aa071c3fd87ff0ffa20043ef88bf0f6220b441d84ef22ce0b9c174811904ee030c0c3839f05320a5c3d98586911b4a3c2ae471192b62e044ad811b18a215744ad89ed0e21162e171843d0b161f82388c443043611d41ad811b186a31c422e837f0e220b8c3d8882911251c462c4876308ea1e3c1108661087a1c441c642a786fe223458d82530f9a06ec15349ed99b215724ddc44f15a5263e227921293170fa41e5495b8aba02fc4aac44f06e62b4a4a9c45d20451fd622e837f0fe91dce32e86910ee61c5c3d2455d8aba3292451c443045a45f4609488d8b1a2c6a1c4c38907b9185630a90a089b7136c05545938b261d02445d2a305ad209e00e80f28e2305fc129455d8aba0da405f449d86c212722aec711017e32945cd8c4517da10441b98cf70aba3224413811b18ce08b465d863f0f9a17e459a48278236319c1b080ff0fda1fcc3f887f70ff2209c3ee8833119221541228cbd111632e4063849c9117113c1bf863f088611ec216842f020e32ec3a48c130f320f0438e8342874b1e646a283a4872722fc221863f22ce0e4c1cf8b308abb100422783730ab91d5e236811b1702314464b8443018e0ccc2b587f30fba340c0a74393843611143ef84ef22ce02f41c98d4c8e8f0d8461a47118e2232923a2c6750e351c4620e80be8deb119c8ba441d86e6119c227920c8837105481e4417832a3b821d3c0fb0696243a1a3c18d1eed0c0e232913a8557) (q (ReplayFast.packedGroup 6 0x3d1c1718f26812b105409185ab0a96025436f817b0ada439486583c321a9025620a82df0422025491282348153045411c80bf034a073c3b387690ec61dac13c89e7081e31c465080a913c62f540e38f271e9e1b7c36e83d10d22197438984fd0ac502a63b487630ed609e490784150f1e048c25a80b10cba02a43bf82de8153048c302821f012a02a4912812102f6465405c856d0b2a18c4325858121963fb41e090d485c701dc8c941cf847202fc0d28279022a103c7978239022a069405f8279081e0b8c0e78c71068630d432e879d0b56412449a83a48687048c8248f2f0cba0f543ce8fc10b560f2481942e3822a08e405f81a504f2103c091876b0ed231c417184151e5e40f425a80b120660f047e042e383ca05fc7e0427988a22b4a0d2c23903d2073c13c8115034a103c1718115241e1054091837b017e453c638838d0dbe0aec36e817b0b0215b41a685f106850d367ac834d1ea50d0e6508c71022a08e409180b10cba1e743898342871b048c1bd80bf05c604549078415229e1e342f8860102f616042b68f57194231c408a80bf229e483c22b8239024602c432e879d0f421c4c2d5842b0b1a0d0e3818bd5192e071c37b900e85c70454207877f02460dec05f89e704720454907914f0c0205ec2c0856d05c63d5c3c78457043e1e6c3f78763082a0e341d481a319890b8e09182e3024605ec2c0856d1ead0b8e3b48415096a197422c843f05b9069613c8115081e08e405f827902460dec08a865d034a1e743d0842b0e260b8c8a78457186a0d0c36f82c70dba106c3ec87f90be214e21a1c11504f2073c171841502460dec05f81a5047219743ce87a118e230d421587130e1e453c22b878d0be2180429c87ff0fba20b41a1856f1e6e0f0c798456f852a048c2c080b10b1a106c16283110ade0f0c1e08fcc8b1b0a1c35382dd064e0254912441b8e060c9c05e814f093a106a2b7d0fd0e6e04f47894539986a328442a8bd4871b1e3c3cd87ef0ec618142d5845907520e3436e843d23ce0b7222cc26d050e0c4c305443f812a02a41f18581247d02c630280b0869b0f0c7a441a584721da40e78279022a31c465081a5038e2f520d2c279039e31c461a845d04721da4650875505c6045405f834d034a2f541b38c9c869b02fc13c812306f6115c3ba82390ed20b8c08d8115186a32845ea8c51192e2154222830d8dee18ec3fd88bf106e1e62171c279039e04541a682e305a2048c2078f3307aa34ec7e442e3822a0c34091811b05c631c482b840f1e6216ac1ea903507923f0a207cc3501fe2f521eac6051a210d3611c865d069a1e74168811504721da41dc8c7102fe3f221a6c23911420c3608a811b04721da4171845884f302fc11c824b88a211a413b417f8db6266a08ac23908ea1984129890f017e045418d80fb0b12087c3c782790e8e226c38a834d08ae453c3f7843d049605fc29c856f154619ec381430b8816331213cc279022a08e4185866101f6243c2d5847504a6048c20786dd047202fc2c48763022a0c6c4f3847513c60ea213cc23908ea46ac3c780bf0cc203ec08a831b13ce243c18585ab04a6196c2c4821f03ce008c0bf817904f2115c632843d046a0a0418686dd0f060b6213cc239061607a405f8115063608e444c845505c610fc23a866104a646ac32d81e702f206ec2c4875504f231c2185ccd9047109e661a845d181a314437c82e506fe0f2c41c8821117e0cd413c83010c120e8418a42e383a22c6a08ac115047211d433080bf043e1e3c09183d505c6243c129845706161fbc4f38aa3034303a40d0823487ab08e423a8661017e1e3c1ea865b04a60c2c241c47519b246ac0f3430b88ae087c0bf8179061608d21ebc6f7041d0f5608a823902460b8a125c3d7049507462c68c50822b08e405f84512452101c05bc58908a248a423a866104a60f5432d890f01f6087c3c7824b087a02dc18582352356081a05fc0bf0c8e278c4f387b3090608e40e881148e7b3c3c726813f1d39074623a81d5050a02862c48763082a19840e880fb121e16ac23a81d5075202846894647822a255411c4605803a005c09042a5854a0084090445998e2079458d86db1f85103e20a82df0c02028427a42e3874e0dea125c17f0719073e9478238822b0b8c12582390f1e02fc3d982210b1203ec3308475121e074412981cf016e103c08a84591819045605f87b308ea198412981cf03a203ec48785ab074e18144f389e302291816204828901420b5a22cc6f9089208e43d980fb121e03f4387889b1702031463886051869103e22c921e871b1cf41c642e3849608e423480bf080a0b8c5ff877316de0d8c37c844901f6198448780c50e1e074407e840f189612041b68c250c0b0b9422e92888b470e9c84b434586fe110c10d82e510b90b8e11c80bf05c620042c4824b081e12041b6866103a2243c25a84690b121d8c4c689910b4625e2171c0bf04960d14207848106da1d5c172882f047211a423e842106b611148d5860518322e5c5a3864d08c20b8c3d2837f038e0cd43fd824c85c711843b582e307be06ec1264605881e12041b6875705ca1be41ad825b0c7e031418287490bf22f921a2c24b017e1be4207848106da0d6c11c84690b1203ec330890f0eaa1c3c0e8825301fa06ec1a2890f096a1b2c3b18604868b1be42228b6316ee) (ReplayFast.packedGroup 6 0x1f9c92e8003011a16ec01887791c110ad60e682c71b6e00dc03281cd058e0ad41e08d5c86a716bc6a042b58d6a0a8440c91a7058e00dc6ae8ce103f20fc20e6c03705be1b641368435085e0f6c01b82df0d4a1dfc3c98791084e188c314843b0d22123c2ef87850dbe11ec15a835306aa073496b8de6839b0fb42628d551bc638142de81cc87db335c66383c30b7a270a1aacced1c361314704435399a236bc2628daa86631b7c15ac78f13f90a7658d817597aa09645c04037853a0b2416282b5059a10e4213842f086a37b46db8dd106a6384403386c10ebe00dc1dd83c31c6e05d436583551c5e0cc4255881b10ca3d8c0828d410efa11ec71983b3073e308a0bac7910f1e17543bc40379b6e38448a6881500d6019c243826b1bda13040218623085e10d41f683dd0eda1dbc21d8dfb0986387c10584f502ba058c68f91591a0e078c057803702e90fb66db8e11229a20648d38d7b07e20fb40f681fd071e350408289a582f2178c0da475f859a0ad46db83531c220b246f68d5d10a20f0440c91a71bda35ec0fb83f086a70b141668dd1056a36dc16489a50ebe36dc6f68d5d078210d421783db0872271c6db8ded1aba0f0421a842f07b610e41a949a5859a0ad46db82c91bda0a7426082c5087210bc21a83d11c6e0f741e189a513da0d4e1a98427085e27124f6c9a5059a0ad46db82c91bda0a7426083d11c6e0f0c21a842f07ba0b1421c89c7884e15541aa89c588f230a24d2c2c5059a374415a8db70ebf0cc43af48918e4238aa3afc75f1c5d223e1b08a1a8d6336cc0338e0c8947137c2e9820b11710a7616282cd1ba20b2416282b5059a10bc21a8ded1b6e0a74708806709461d5444883c301220f746ae881b0416219446b85bb020a35046f68427085e11e46bd81fd160d00ee3c9879104da10ec3488dfb0d5e00ec71944a3859a0ad414e8e110946026c6db44a3859a38dc15a8db70f261e3c1958331134a38ba21dc7930f2209b424686b10d210a76166829d207238da14ec2cd056a0b14164843b1bf612142478db71bda1e4c3c8842f086a09b43aa86bf07860f744e286910d261aac3578e2b1c661ccc2518e2f053a1d7e19785551a3d0a766db83c30d7e01bc14e8819111e1d7c2dd84df0c4d128e19886e3094527166db83c3087210bc36683551c5e0cc426f8c2a8877123c6db8ded0f2610e431687910876188c217861b086a09b435884d5068e1a4471b83dd0d9a0f0c1aa8e2f066230aa4d2c6cb0e35268e7088dfb098a33824cdc6c10f4e26468ae80c0931b0be48e849838cca17320dbc1b1080a06da367c6c30d9e0b6a3dac39f0f690a3e0c7828f19dd25ee129817a92f311a43d049738caa119c1294969837a46e41f482ae915313ec4544935886610b41ed48178f4e4acc3e78816800b001404348dd80d202aa46bc6c123e923061d08f9a917711d4129489b889a1cf423d4899802e349a446c44d0e7a11f243bc6450479218e66a91e1049120e63e691e10b71093622f824c8b27114491440ed807203b210cc44f04310e2e1c58592886f10dc00086f1084a0c92417c6d924d920ae03c927a90531a8466f48218ba61e92400c447045d1ece20f83de879b03fc1e647a580f212fa3cdc015001603c23bac6d50d211dce40682dc8eaf436426290da85231d3c14886b28e8f19d425f473d8852107c1d847378a1e3bda38ac17d03611b6e13686da8ddb115443b46db84e20c8235bd0b1094a1eb435683b48cdb1a8435283b08287050c25344598d464a7a0a5cb831932031c54e414388aa06ac02582348283050c39e8f0f0282052c7244143828611621c1c383086a0e14666464984da22ea0e5c6d30fd2072a2d5c26d0b55191e0638b3681c30384013460b8cea1ada304c65d112e11d41e882528c0b114c46b45ab84de0b5a2d3c6a909491636214841f076d15be09580888a7303240628b40895b0814129414382863bdc09d8e868287050c0a48e4688b3410c46e8e7e887f12fc34085948837115410f87ef12d210f2207c28312f50fbe07283ee879712fc2ac43a58d76025a1c6c01511810d3632486ec8687478440e424d8c9a071c126431b88da16c2171c111121d0a9620f87a08387032c37d81c2842311842dc40a1a39e028205bc1bf055e16e2050c2110cba11a40f48095150629d40f58a8f06fe11740508a51043a02dc1f48a2524fe28ec4c78a6505ca0d7c151c4430c7e1be442191c1117a0e7418a40b783d62a3c54184690f42468c387824b14a21d5451d898f14ca0d7c1728443043a11741bf863f0df2210c423866d23821fb445e883b062a0f2c1d0824122cd028632e81eb151e2a0c05082a3016e0c6a050c8f911ee19748d1871308d21e841f48a2501420a02151ca83147619740f58a8f082207a453a88f911ee197423487a10eaa468c38991ab05022acc1518a250143028414681d48547086c22e837f03820f2c41c833523062992108c411042109e632f84670b4d0846108848084730a8c88e421186f2025455b41cf8df2083a05fc69f0d4e1e3204ac09506b602fc11c81e904f21d1a0bfc17f130506962348710822b00c425640b98bca0a9434840b180d233ac0554095847207a404a40a98d560a4a04ac239015219743d0841f0f3a07ac2708115017e069413c81cf241e10542078c71012a3d347a883c3078a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45bc2178427000620c401589a30f1617fc23e82eb12b2139a418c01b002617fc0554819811220646bc82d30dad2066344867b0e06017403e836908751b5e247848d0dad20462bd86ae8387111c0e147e788a211e23dac18f1ec11dd60de80ff1e451db62b2875a8ebf11a493f475b8cba123c00d8491004247742ac4757891e12347624745890622ea36bd2e919911b5623a91aa8da71fe440e447b990a11ea365d16f085e16c235fc22d214a167a35cc7491f091abe04a88f9239e279a352c37921251a4e3c58eac8cbf1e143c48eaa8c5b0e041fa846307b5139e27389668c3f119c8fc45d193fe063c48f450f920a25440df892e8a1b1a2433d8491091a14bc29883190e09139e48b8259128105164f886890cf61c0c37b805d042627f2044c01b0026481c044413989ce04e40a28f1089cf3a8409f8e4e824f049c0968e4e89af394409c8edc89a3087c322821288771bdc37c898887e3006c00983eda39e02aa1ecc42b063d0f2617c899a86ab274c24b89d886a719744bc433185760b1c39e91b0864b149c18c80f48627215c82b43078c860c1a188c65111950b0e32886308567087c2fd894485630dd41418322851b123c248865f05190a4e3f8887f0b390a36088855a8513143482e42138f1e194c8b741c9824a021a02bc0570391076e02d802f09cd072601781f9011904f63ab8e9e822f142c49841058d2e2632032c6c1098e052430f40498dca1d14381403b877616ec082403780b600b40ff808c805735d466584c51ae1000e21c842f086a00dc00182b705620acc01584c103b61b5435e843b1bf633842648e1f232e2084686402b8056072400182b700761b540248e1f0c4610bc26b897b1af501264088e1e807700ac00182b704da00ec357813d1c2100ee024800305660ac415b826d00ca076c36a813d08761a4c146803b1ba237ec6ae81490062142402b9110807701ec08b803b1bda1cac6e38ddf1bb634dc39987b4822f123c0bc80270c4610bc2e98209245a045c8ac41db8056072600182b71c2104f63c98791091e1dd2032c02b00060adc3c9879104da3844715848f0daa1aac348404980060adc0ed402b806e00ac00182b719c100ee2ea803a805712bc00182b305620adc01b8427086a012426084c71346203470f85ad0b5e0ecc015404980060ac415b82b31bda109c217878f06aa11e46498601163900ee3c8878f0da60f643bc402b8d72014421c84270091000e00182cb1b6e00dc015803b1ab901260e4926b064900ee67080590f061e2471b8e3307921afc399875b054100ae0018401081610541658db7006e33841618dd1005637ec018813d00ca084c01d8049126500ee247803719c201643c9879104da1f0c3e08889112a12ac71786cd0d2200ec349828d1a8246a40bc8f208427132470f85d31022231433a800f0525019601b800305860b2c670840b005604f42478dd10f261e4413682870d221b34032413d99c237ec6db8dd11c22268c0188049251900ae01586b880cb1c947174049828a35ea015cdb700a2374421c842700560c94935872d1c3d00ae0158e1100a2123413681c91ba2387c0a484c724f2347c03880b3004e05e46a0802d251900ae21d8dd10d9a38bc0158d07063a2242015c43b0d9a38bc6e88439084e02f419282130e4e387a001c037085e10d4001804907da0cc416f8db700ca0f740158e11027a134440685ad0f1904f60328e37078618b430d878f1bf604f418983111c5614dc683850f190104f603c8e370f220d4c6a0883f027a38cc0078289051a1d4c2fc85e303cd0d4e0bc85d30412231209ec1ff107e2294719838f23d500ae02483311b6e0fb401b82df00ca38dc8fe881b24ba0164257802b1bf6268c01883f080570cc41f68049006e0b7c6db80651c6e47f440d84af24ba016421d86d70ba20c44683802b06a604f40928e1f0a96347a2e8ce370d720e3c1aa88a480cb1df42e880651c5517463ca8e3287e302341aac2011af50d4e01b808b010e13044d181ff06a62032198c6d904da1a9415583ed00921e4c3c8842f0f1e10d421d8691066236bc3bf83dd1c360f0c4e6433186aa1314198435586aa1dfc704435586aa36aa1f6c049006e09b467086a50db21e4c3c8869107da1dfc67643ed99a20d5621784350eaa0f0c1ee878f13990aae3c98791091e0aaa0abc15724410d1e0bc820903cd0ad62478346809301246f1843b0db237b20e6c02b027a022a024cded006e335c0248de7098a369c1638dc3039a1b0c15a41cd9b86369c0e682b5906237c20e6c7930f1e1c6c195809a80931e4c3c8826d091e37b435282aa800707341638ded039a0b1c01b87930f2209b40018755056a36dc6ae805923fa07e440a881b24ba0fb46fd84850062023404389a30992123c70f88a5071e01241f8828706aa1a421f8c6bf04d647ac1498e330d261aac3998e2b11661b8c2a18e2e8093012468381250a8a347a1f6c2c71b6e47f440d925d03f21d5421d83550d720e3c4524355858e36dc02c83111a0e00ac0438125027a347c70f85450a961b5a032c79300c90ad616381db806e3382032c31303b5000e0e682c7086a10bc1ed800300ca1b4471b40658f221e3c71b85d10ef1000e0e682c7086a10bc1ed8037056a10ec4d1806519c235746db83c103f2000c4288e1080071e443c788191036) (ReplayFast.packedGroup 6 0x397c0fc8f9a8cb307cc0f88ea881e7005400580f28c1f18dc42446058a26183c2ce447188e2494a2fec111255517be232836d22a90c4623283108ba315948c4449b8ca2126a2c3c4510c8a3c7c2c3914486231044188459399d2003c27a458792e6004c301450fa52e143c2dc4577921e14de2a580fa8a63194c4bc42af8cb21e72124c2af049114be31c81950d7d143e43f87fc8a1b1c5c389835084c700bc02c82630541142604a88f6839b0e6c0e640d185f60342009c0b3008e004a281d159083e08ea156c67f07ee0e043408675055913c63b5868c89cf015440944d18dca1b341a844cf8c8615fc333410b898e3d7a009c013021512e600986048837004c20d41d78026075a24cc0130b0d0ea600983a8891f004c2f741d580260752246c01315450a060098280855b004c156448380261f5223dc013105d10ee009920286a3004c34840278026009a183c4c91a090ace226847a82af0c640ab428d8cb2133a11ec131240108ae1fb91b084272c4c549825f16f1081602284a6831705e410280410315076e37c86f717f507360f98af915a2071c58041a98f5e1d740e641898156010411e4145898e076a090c04100d6081405540e1883e451206ec18f0455035e29a84992385034e2188423075d022600980d701c101f600980dd01a500960128fc31d0207c47bc40259ece39640f78e6a8043003c926401380261aba00dc87f10e5004e2ff86af0352008400d807d01121994331916f084e004c01282130bea123c0a2848d0bf627f44d18785086a000c3c583b1036a45141a889408113006c0d480210112245c474825d12cd022600d83f50352008403e8655060e45ba00dc1a90036004c044878f0c36188c2fd80ab051a27f2044c089091e194421d81a922de199c10f81450bea0a342fd812113ee0acc0c4891a84270224109842d0f4506a635783070352195411086ca835317d42f48021004a006c0f1891713be27644b381bf0352048427387b5128106a60108917090617a44ef8967037e009400d81e30bea1304344867b0026123432290a3115e260407289d303521c2c37e90048923194c3ce44838d5e00842fd89ce8877199490b43f58c36188c333402180421aba1f8c44f06e61bd21a5c46306950fae1fa91b086ef40ec83d833d1e6d0d562238cee86970fd443c431186da1f9a0a2c01b002613c405540218112123c248814500410c1e0448491091e051633286ea8043009400d85ff0bd205143318021044225cc8b781e7084e420a010c1450cc617fc2fd83f10bd200840448519004a006c0f189fd051a0c1c8b78d2912550c1e247848d085e109c4d1878b08f90a36247848d00561b5c8b7414581120c42010c0210243009400985ff0bea06c2010c451060642442289145043e0224247801b0922123401083110ca2158c2b9857722de04840a292a90b261e2c4d1424788da094a0dbc585031e140c42541a986aa273a044c0890d5d050628585091df1022614681410aca022424780250036124424684d10ca60d2c0db81a9129224bc2b3821d128a156c2fe85f30bce03f4482894d0a1e078c4a882470c6a3f14326858518f21fea0dbc1b7060d06a62fd808902820a342ff84d1091e12341bb85670bea17440d48f7b09863df21bbc08902820a341a5876d13e21c644cf81c3130a0ddc4e7434b8112194c012801b06950a360a08089004a006c3578653051a0d2e23a83eb04a50a362b281b7060e13442ff834b051a25221a5c565060e0d2c146896e869715941838259123e0a362b38530836f1a2433d86f10e06190c28680010425050604481b70696050435784d10971050614681410112004c248848d00421abc268852f01e203e42bf88588697022423a8661004a006c12983eb0d5d0a360a0828c836f06dc357428d8d1219ec38241b7890609e41a5828d011211a40a086890cf60094009848d004206dc38290910c86199407c843b1e363ecc889852f045225244a684970a6317ec0bd4483851a050424180888a5f1a2433d87050f1e194c29786430cca10ec835452f8d1219ec3828491091a14c2241c6890cf61c14684878f092212343578653090614bc298d16f0a6e10ec02e452f8cca1d6a241c025003625cc1f5c5ff09050d2e2fa86ae851b0a34044414181120504146c4d10d5d0506357834b011215ec146848d02820ddc344867b0e0612e41ba83ea897317fc27343eba0861ca4835437786ee26ea1a5c0890d5e25541a5894086a323a412f891686971974012801b002623a40f585ff0bf617d42f489b903ce245c0d480ab139e27644ef80850d890bae82c873720d50506073919a8113022434186890e360bac195867b091e12440a086af0ca2190c183855b0de20d441a5800122de1c1417984b90e5a000c247848d1b9636346e383eb1b4912e6001848f091a36cc3588df71c1a001c360803d0d3a12e20a0c0890d061a2438d82eb0cf6123c248848d11fe044c7ec85310a5e039c38240898d061a2438d82eb091e124435786510ab60d441a581130112006c00985ff0bf602ac0a089fd0ada1d5a0a0c8ed11e2159c3ab40898112006c0098811098217fc3c580ab05ae000c8b786452412050447f48118bf627f22a3c183017a08aa175c6830d121c6c2a388110d5e15dc2b9918b0cca1a2433d848f091a008438181451032)) (q (ReplayFast.packedGroup 6 0x2c0388fcd09d22bc4938929f1f0e41f42cb81f102ee066201dc029209241dc1698e8f05a2415c01d84c1098e419c782855515e2174c2dd907b1f0e0e947e6403ba0ee00a482482d31d1e0b4482b8035005e016404687c30f82467419d907d007a3e1c45b84d3007500f683b802920920b4482b82d31d1e00bc02c8035011a1f1c8d383f28077033c833403583fe2bc47c340299b063614014906700763a3c01a905f02da41da01ac035007a41ba01ac0351e6e00a483387270aaa41ea01ec0351e6e00a42a29066806b00a4833805f006a04dc837854320f612ac40a919d06c6030201ac03d019a00ec74780351df600fc02f802920ce150c0b1907b0d7612ac40a919d020a030404c82f30a4e03d405692de806b017c34e802920ce0bdc7208129015e201c37788950a1612ac01a907a852b1e2c82b403ba0ee01fc1ad8275052a0d5a01ac54320dd00a613a907700521e2c1ad829505ad00a601490770d82019c01a905f007a130c83782d520ae00ec40a818ba33a057619d818a807712ac3d3907b0a963cda01ac03b006a0336396906e807741dc35180290982011494f859709ea0b549328af11f9a415c83e8f87007205dc0f98198805341dc360806706b609d401d8e8f0e5a41bc01a84f30052417c0668d9d01320c8c77d869104fa2974403889506c20a7a014d07700763a3c2578029062500ee017815d20de00ec77d813b251905760178149251900ee01790771b3a417c34e80cf100e214c08291d10bae02641798ca6806b1b040b1815d1df63cdc17b8035102e266c280905f09da41da014c03b1f0e00a40c5c78520f900ee36080670316205442f82a10076235a189d06705aa0c4c7e645218c7206542cf44a989524a7c290851b0eeb1684318476f801e002c0f3476da4ae1d823abc375215108de11b802a8e8b1d5c47240dd8c72037230fc44d0c3d08e6235823886030d7c18043eb88c60faa151c21b0545083622e820c891f03a424746f58cb6265a08cc45d02310e0e1c68cdc86df10cc1c1423986de08e2187c69f061d1b862258c128d37112434d430188920c0236dc0351e59050e3708142897b1a7c41441358aea041c09a8225044612f404480270942474a2f2c469235510f637a89628147028c229802a83c309c4139878f08d210f2011c8e51226265400c802308de16ac4db81e10bca1dd44b140a38d1619f4138826d063e028c36d473793c6102c01546ef806a47148e846d78c4e1c32339c67312791b2e2d08492854b159c0bd42378ca617fc36582a5046d1b2e008802304da17fc2fa81b10d7108de3658011004609cc13685f50f1208da35fc3b70f120eba35cc7830efa0ed2297c5850a5d1abe08891688d231afc77882f91de516ae11085aa8c931e0c2c445ab8f1e11d43f7449b91ca0d8c4bf43ed8df21bdc4c341af8c86126a015c5ff0e8a17d40d7802b122224843a48637082216ac8e7835b06da0dcc466890d12120b9437c86ef0d5e0c120d7c0110032473c2fd80aa805700442ff8745003217ec1f685ff005617d40088023036a17a40d7878b0efe1db47b3802503ee105e0fe8e52835f1d14208864880571d148e786d70e8a17fc33e80110032008c347802b08a206bc2fa85fb0ea602ac3d7929f0f6a105c04286b8882f004400f80f1004606bc48888cd12021a4420b8920805717fc00880230bea00ac0da90a68daf1b5c85187368daf1d14227876f0057008c2ff8011035e1d1484186850cfa09c400c868f04e617d42f485fb0ea61ebc0f384bf253e02ac01589730f6a4ba421e84690dae021449346d78bfe237c46686d711a51dbe8e787458bfe1d142fa8913135219f400880230d1e1d4c0da876f13a91ae646f88cf11e6063435c476d84de0064011827303c634c40f347458e8a1db40ef88e51352428c4bf86f90bea17a44ea820f13b51d163b685ff127a09644b1874513d11f5621391448f6b09b47418e5524863a342cc89ae8f5f004401181b50cfa1a3c3a98919135a27cc3b7c1910d71077e09181df0e6f194432285e9043e17fc00880230d1e17d433381b5115e16548a2842708ae02d431841df8bfe1cdc0ef89130eaf097c49e41df8bea1db44ea875703bd1cde09185ff2416008c2ff8011035e1a1433e80190d1e17d42f485fb0ea61db425f80ab253e27543ab87371f0a1d244d6476d8bfe244a3a2c019004619543a2475d8d1619f48a784570e061b6a26bc97f0246004400f893d01e21bd40628ef8824f049c26b475b882a02942d546eb84de004400c826d11164ada36bc8f5119e18fc41c845f11f613c447041df8b2e07b44d4893d0dd618e43a487f110fe4a5c4ed81df136e1b5c1bf88a283bf09bc139846d03be1dbc1f24757831e064449c473784da1cdc0c88757010a1d6c7be82011f321044472475b898a3dec7d482010f163e5a3abce571cc21e2c3c28e59073a399239bc8df1272021412f8d388e2f1c5c39b8fad09923e9239bc4c5098e3e9a38bce5d1cb6130c72f46f5927a096c47246eb927a08b44ea46d793520fa448946cb8022008c139826d07620ebc3a881b08d8b004400f80f110c203d235fc2ff05f64082358c41f07b51abe05e8691230a2472348c901018a2422346c37f13151a2606480c716b51a0e03880791fb119ee37c86f714bd196632c8e711fee07fc7b646598cb2) (ReplayFast.packedGroup 6 0xde44f489e3244608da01cc2eb02820a2201bc97f127a032c4e8403386fe1ec2018c77d076100be2498630804700cc018802f003300441388019003e27a4284878f0056114c2d581e9046e459420d9231004500ce018802f002209c400c801f06f600cc01b89e90f1e11cc20d81de806f02540174035810a3a2a019c03106f600bc33e868b0e0a25fc37c84d712c60e9c4f44031806211340158508806300bc34586850cfa1a3c139826d012a00cc23e845b08c611a42338465139225d44d380b9043a03fc01583b10e861d44503863706e61a2c33e826f0e0a264c22486f905ca1e647aa8f4b1a0222f2017c02f11ca11dc0184033880e00aa017c02f11c900c6345867d06e61c1446a86f900ba078447d402f805e113423e846911f500be01588f6805b11540d186c50eed001600290768053082c2c94005800a3a3c017803320750016002905700520b2c8184029805e40ec002905700520b448244005805e40ec02c800520be00c401a802d10364974432808d03f23f342b08052806b00d4818800520be00c4017903b098a1324833906f0ac215141638fcd209212cc79b402d806a40c4017903b000a417c01880371e6e00b47e684b3007900b60168096806f00b48338035206200bc81d855520f61a5401e402d806a40c4136802f20760164002905f006221443b0914d1f9a0cac1dd802d10ce1f2c01b808d01163e1c0f68123009a05e401c848d07a900e601a90311e6e04bc01e402d805e00b201ac02f20760164002905f00621a7401a81151f0e00e43e187c1111246748ea80c104fe0cec1798391073200ec83780510a8a014e85e906680a341f435082f3000a417c2eb8501028e475444a802f20761a7413584851b023cdc028808f01320bd4379854320ce1b043b088d70f520ce42c2884d0e69014681d907b06ee1f8a01dc00520be175c280802f207600a48248059006206a41838efb0132011c957815720f63dd479b4039800a417c01a803100ae3f342b09067005e40ec792815c806b00bc81d8059000a417c01884c50992419c83785610a8a3f343c283c120fa0cec40388950536150c1bb402f800a417c16082b705760afc74790312092415c018802f098a1324833906f0ac215147e68f3703f209940c587c2805f00e47c3800520be0adc818869d05823a3c01882bf20ae0aec824826f0076419c02d86db1df600bc3e18889233a175c08280c100a2140404c82f3006a4abc6c7907a805f001482f803109ce015c0174051800a417c15b90310d3a0aec82482c11d1e00ec833805b0db63bec0188105018202641798b508077001482f82c11d1e00c415d9049056e40c401d87c3111246742eb81050182140404c82f3255e1c9483d403b80723e1c002905f05823a3c01882bf20ae0aec82482b7206209bc27380571e6e3f342a2801320de045c77d4039800a417c1608e8f00620afc82b82bb20920adc81881ff07a6203c92e82651e6e00dc833854520de00d42648232806f131401b4035a0de3a3c0a482bb209100ce16982cd209200a48184005800a2bc483b402f9f9a004c79b402da17a40ea002d0771f0e360c6c280051e6e00bc824803320ce05b4747802d006a40ec0149031007601e47e684b30596415a01acd851b0605b4747802d00f6047401d804b20623bec17b82bf20ae00d43e2880904c900ce0179049000a3cdc7c3805120de36742728efb0066014c81d8055216200e4818405580a640ec6ce8efb015e04a42808523013203443e8880f056e09f481840539b3a3bec27286c1005240c448590b10132140417d881680a300bc8248051058240ec01482cd206101467c3802f2092001479b81371d1e00b4263928d20761e2c82b803700a61f0c334919d057e0adc82b8f89206100be0288f87000a00bc8378f37026200b402a82d1058e0aec82b9031207600d41cd80870f86018c8ce8fcd04fe1584334906700a7131c11e402f9b3a1e2c77d905700660b4c7478035058e0aec818839b005d01461698e8e805f40ec79b80551b3a3bec0e487c30f82467444a827b04fe09f4179866901320a7c95d8376800b3e1c002807100d201d40398fcd1d1e419c81d802f206200f402984e924e241f414a802d073e0194028906e800b3e1c6c18d85000a40c415b903b0076419c03384e9101a16b483e82c720920b341658e8f20ae00b401a839f00a241bc420810a80a300d46ce8efb02763f7a01ec2c7209100ee02884d31e0a1d64083880c800b3e1c01d903b05764124002906f1b3a151477d906700730bdc01c82c11d1e04ec02d82bf20ae00d404f40059f0e00ec81d82bb209200e4351803d09d20b047478149057e415c01a839b015a16b4252929f0a02012c77d82f704f6202c40787cf24ba0012056cf8720ae0e6c747827520fa0ed417e8a1700b6085c04bc56120cd00f615d81230aca41246c284e905823a3c0b9804b1f22047404c90670d2e0be40a2403b8052412401d906709a63c142aa85bb20f61aec1689057012e174c7e6403b805241241698e8f00b209a43518d831b0a121c360803b20de057c6ce84e51df6152c83d878b20ae00f404c869705fe09f43718263100e1ea41dd83c123aa1cc47e685490a7e12dc25485bb0ede02b42528493234902b625085f70b0100f627285230b5240da017c02920920b4c747802f0d46))) (q (q (ReplayFast.packedGroup 6 0x6bc0a08311032e04720c5ccb70ad6062a0cbc147106a02f45f5825d0c8a46242b2818b988632dc1b0863b0dee053a0b6c163028205b40f48ca282db04745e98c33194613c4637816d02770d8412e80850ada04ea0bbc08502db17ec647414f81fe053c3ec87db0ff221c481783cc82c7050403281050aee328a0a8c63f0f9905164018cd3182d050604a811d953204741b98144823b04740a2895b14c6047455980650bea28e430f8aaf1502496c0a0411d823a17fc559411d949e04745118259153228e45598ab5028f409c322821f0f1e194c28c8531205214f40b192490c61051690a8a988167191478f9145008e015623680550166494a08eca9915662ad42348531028a047451c4145956a051455a895515662ad42788a8d08ba112c31f821b14c60b9437c835f028e2a041bf8843029347043f688bd19aa0e843cc4147834a2ad2028c65d0f421d8c028414583d229ca0a0c1af1555042e35684a4818303040858a0c825315d4931410b8182279406084690e22028206dc0db01d60062067c06f0e8e4762060c0cf0bd2042c0608a0b129e045629884690239030608580c1019e05b408a89570c8a20d478080bd030605dc242848b0912052208ac0cf0a6211a408a811d8f06450208ac0cf018214c43aa810b02da17ec242848b090e12244a18637035e251c37b8511025221bc4398749110a21ac43f893b0b8a132c2ce909b03e2240a085c10b0bd2033c505816d0c720304242848b091206bc50086f70a2221cc0d2887f136606542ce410b8216193408e8115028206fc4944141819e042c08e864d022a071c4e58463037605b431c821b07f63b5c210815107bd04560b686390436045208ec64d02da18e410d80cf02a214c2085c16d0c72030406784850916121c244811d021625dc2988755035e25b437b8511025221bc3a4888512be171484d81c1120d042e06080cf02da119c0a0810b035e09e42028a0311fa26d406381471fa6224a0a0c0cf0c0605b424389730376195431c85fb090a122c28c853102821d542e2888710fa16742a580c102da165c2fd8485090e199c83091070c8608a47ed8f16823b05b406080cf0b2e17ec2428487023a180c0a289cb0a3205040d782790a9626fc4719189220e1bdc06385291fb63c6a0a2c84519b2042e067816d125209e408588fc823b25dc27889608183030431985d0818317ec0a289fb0bd217ec0a289f90aca033c29890290eaa1914321894313de086c060864d12d609e408e41458aca05148c441518eaa03020a2c643031619140a280cf0ace280c29887550ada0304477864d02a1062e2f485671401051610d89470ad20512067c0cf0bfe2452067c5e913ba062c49f816d13d6033c085896505c6239a0c5c9eb032e05b42f489dd090a122c243818b12ca49cc0dd86370b3a21ec44285c50eaa16220cbc64502da060c0c886071355062e0b685e9019e27720b6c16d0bea275a0b6c5f502d905de0d78a028183122c24380c082db17fc49185e90bf627d4504816d129618fc28c821b140a13c44e081c1022a19344b8860312e6187c0a081af1172152c3b789b10366129c0c6871682db11442fa8a090a6211a484641638cc61914780821f0f1e146429e855282bb19148c4415784b216e20a8c27912d9052631a85130037006c2ce4147890a1224063863d0a2504ee22e81bd01fe04ea0a2c21b043a234449f82791259045624584870229050648785550c1104ee2c88150826f1eb47ed8876818303042df4135894e129400587468263184c2ce412f87ee4322094c4850916122431a85110036166a08ec5670ad623aa08bc64508ae42ec0099144822b030444385c0821718fc242848b04be063c083c2930d31041632a86450ccd0346442887a819f193410e848b0912183c443848b090e06fc2e040cd8f9a1f5c34640c18912122c42440b98ae6065a01dc0751e0900e601c803a815b011c41381b080ab195402a825281471b641419151097a14b4177874d003d027e29185a6812f0324172835d0f7a1a6a045d1b30115023e22b823a811b19442b989248117225c15781e4811302240458ac5032a2c82045c18d03222e1a044cb6915fa063c62b40878dca34d2008c0110269004e008801280fb0044268407b80221432033c01105590196008858680c7004403e405b8022022202cc0110555015e00882b480ab00440eb405380221262028c011075100f6008848e806f00440ea402d80220a02015c0110905009e00889bc8047004423d401f80220d4200cc02700230064008803700a200ac22a85ab13d10066008802d003e00dc2bd8011003200dc3229028803f0144011801f0eba126a00fc03700a2007c011868b0cfa06bc3ae870507da411a01bc05113c500b6008805100461d6c3ae802d0056278a00fd23111c9006602889e88023008c90a80530032278c00880230e6e1baa008c0230146008c345867d12fe004438286f90afe411c396906a80231a2c33e8011003e25fc07c80370e1600f477c4019927a014c0118011003e1d6c472801900aa25fa029c05300a2008c137826d0e8a10f448989e30caa1cdc16c82d70056015c3bd858913d1015e39e84ad0769014e011805300a21d6c3394053804648540294055893603c462a405385c627a2028c023242900f637e89d08077050477a40238046) (ReplayFast.packedGroup 6 0x286c1b18b1d0bd213c404b8b0703ca071c0f4837b1fe109ee58a8033029e09ec57781e9163909ee13d863b0dee2b8c58e844905ca0dac56180cb226a0c14412914b109e08c42fa8b170bf616640bd85670a2909ee1af8ae2847f043c17c414f829e2c6a031c4550c0e067c031823a845f41cc3929044839303f4929416d8ace15ac50e415395862c5c0ca8afa8233223c5774033823200cc0a7c095239e289208cc033029e19dc0a98ae70df22cb408a84f10bca2b1c5858b2b239e287c062880302321fb43698ad882a700cc0a786770dee05b40a9845100ca045457085e921062ccc0f282ab1621054e07b8ef902a603240638aba82db05b40e48aed15ee070c2fd835f159e2c9c82388350ace0c020e4c3790a6212043c0907082db0dc490a4153941e032c509414f829e2554596414f8c76473c37b8153106a019408a80bd06d2053c570415382a60da44aa8ae115ee289c567860306c215ac06380fd02d9054e37b863b06d225540a78a27018e2b3a0a7caf7144e0d840e4411980ca3462019cb1d16362c5437b84f1045e286c2b5803315aa03ec1c8870f1586334c3f987bb03d22bbc1b0872e8067286c0f48aef006617a458c40338dee18ec2b5836102a62b0c0a780bd01fe13c4583845f043a20740e387fb0ffe1ff441687bb10761cbc38784910eaa046419b8367162e1bb457d8445006508be1cb8b150dee08bc5718677047e2bbc0e19223158508fe11f84f1160e17741cc8b18845f13c4583845f047e2c5437b863b21462b0c225857b0bd22c640f2864d103a071c43187fb03061f7c45f822f107a02f413d872d0e4a403c808900d0e26376213dc57b162a0dd413d8fed15f6159c3a48b130be62c5a1ccc1e50557071c7e5427b88a60dd41419173056209ec21882aa872303ec36a864507210e5e1718ad48723198423a878f121e154437a438386f245521bbc1c1037e2f121abc35716d606445c74357831a063c62f41318a16141409841b78fda06dc3f84351a39e025a1a5c44d21050d160e081bf178106de43f821b036d0cfe3a4833e825704ac7214309838206fc522419983322db40c88b9281a70c24069433b850609d42a383b483bf0fa40ef43399452032c51f431f83064322189c34b03650c46172835f09f10c1e06486468603059483542fd87be108423e42fb86f2106217cc09302e10bde087919285eb2c9c24b8b2e85df0bbc06380c916910bbe9698a2c85d71a2451e80cb14cd028e20580a280fb173c03e427d8e5609f216ac21f072d09c62218270857f114c84440cf89aa033a033c46b00cd00f618e803c856b096441c42b3a322177a157c18f189904ae1b0836317dd01f6915807c800300040958436855b1b94361871a85571a9c1db42a7873a2302095c6f102550a161428ce685430a0c0699172853f0c3c337429b85b61b3c8c942958f2a3a32149c1f91ca90a2633a8d8885034384897827d8e4244c213dcf93064509d6141899922e503ce0798cf084e7174c7ec427186fe0634153426f98da31ac24b8c6884db114c8b5426b84460ef2134c3ab146e28840c68a7e84cb2034861832681af035c2ae40ef88ae451206bc21f0c9603bc27d80d6811f036404742638e021bfc00f423d98b212e211bc6750ea503a62c7874081b30364074423380de136a10bc0ab09ea01a4128420b863e0c8c34f8f8c836b005c00581b48407343c88f41e1802e12fa074c0e90031077e0c8820283b71cec0c0859483af1c247bc41418cf246ea04bc1410bfe025a0eac63b0dee07262b5814e8343115c0d040378826119c4d0899d00a2162c01b41b182fa46ba0d4c2830565058e0f3838302f2492a0a3c6d70ce1030606087aa812f025c0a381e91665051e04b8141163206bc579811d06c2051c565863f16561bdc2b5815315ba195430180fd166614640f5861f083a1c3c5868b01068a2ba20a9c0c704b6053a0a3c1471665025e0b1809702a5062e84381e2828b16844544097828206bc04b40cd89ba430c8cd4097819a025c0a2818b03d232da0c5c11d03d2097c66987f310ea1fb43fc80c70c7e1bdc0ea8beb0c1a46e464383fd208219dc68c414588ca050408e861f0bea0da40d880c7018a305a066c11d012e097c0a081a9019a32dc063818b17d5033608e825f0c7e11a4329853103d61d540e48c3d17c631fc23080ff037a091406687fb18c21f7c8aa83730289072608e825f19a61fcc43a87ed0ff2031c32981eb0c7e25540e48bb303862e9a0e4c1c90c1a075637b86c883930f348dc8c2c8353047404b825f0282119c30f85f50362031c0d48cb6836306cc12f898f0cee03dc77c8ee1031a076a0d4c1410caa17d44b9860308ce047428c853103d601442a5876f0dba17ec90484a70f061df423e844f0cee051435987f304ea208c01c8c3d0602305a01cc03905d506660c6818f18c504ee31b87490629025e0a0811d1732194c04b8b910c86066409d8b4483331464301854b2051025e32981eb16ea06a45a2819904ba15ac07f809712aa2d5a0d4c61f0bea2db45c9844507d206441bf87490746068e8bc883c827707a45b081eb0bf62dd409d8b88833307a45b04153823a058c5bf814102a606bc64a419788be06f40bbc18f10c505b68a484ee82a7097c66980c70ad61fcc3ee8ca303d230cc1b0817702a5058e0b1816d0282)) (q (ReplayFast.packedGroup 6 0x9f41408727226d077621081dc82ef19340df8176836f112c2228a2e8263193c2fe811104e6199a06ec259031e3dfc0c786390b0a193410e81b702620372183c8992459037612c80dc860b16745f4859a86030d0c66942f5883e3bfa09dc3010275065603784be82db048c0d841698c8a181a032c03317aa31445c08443043632840088c3508c232940328c0d05ca4a3c638816912a603f440f80a502e215d40b6406580ca325c072c57505e901966288ca117aa19342fc8c9d0b0a1d240ca821b01ca019217cc7490a5d0bd6052875685a314947ed4169843a11141bf8d250499039631b858502d2141c072424f8df20b420d8c5ff012a2a6c3af8ab682df025454d40d5883e094a02dc5750226195c06a84fb00b605ba06bc64b0aba087c073878f0cba15d427d81b1093e035a0d8d2670362093a176c79b19e10b9e03581e2857f10843d9412988c204a2157c153055e066e0c6819116f905a63a48f3c823330dc22e8c72803b00742048119057d03060b4819b017702ec060419784b2065a16dc63919b5085631b833e81ab043c10a40bb81aa02ea16bc4e309510b56438887d0c090b4637b8c0885671bdc60d42ab860e14e45d142a3888e342c40042978f0a0ed2149c1f3052509ee03b82da84d719e433a8778849f1e3c32e87e08463029416f42158cae15d494a41d181ce45ca0d3c743067505d62de80048293031c0628bfa82070b341da40bf817e45ea008c379002200ce1718ca480230dd46528c510066040c00840e5888a230a008cc0d194a0d6c61a80e517aa1184172821d088a2e04008829d251e31c41bf8847054620cc3708ade802318fc23082e50df20874222801101fa4a3c638837f078e0522008c6f90f1e087422282e508c24a3c638837f066a210c3fd88bd103a05d4650801119390396072864b07de107c2ba85b300a105d63a4897c80670de40198ca480a73ab482981fb1f3d00ce17180a1006605d40b08375033a093c0d382d10dba0aec02981d0834f0dd4127819d006605d40b081a7251e07460e8826b20a5069e0ce8375049e00cc0f6817502ca100410a824f0bda069a0bac0330462325c37b8175033a0b4436e82bb05a6014c135c1ed03a23ab40fd81f51f3e3fec92789a503c908c60ba819d06ea0b4436e82bb0462014e237876b0712014a118c24f00660744829417586ea05d41278033033a19740f581d1220108b603c81e282eb06741168401049e00cc0f6878f0cba08c414691ab0ed2150c29e841f20e205d411a82d5047606d430b82b2846307b410a422d849e00cc0f6819d045a069e0d3912e845b10042f6821582fe079480a41a7992e159c648419d86ea19da0c9c17923e5061e21086b080b709ac02d416d992e053e223927c826f0d7c92c4129849a456c91d41038cba044c38c8128806700cc64b40c1821e0062019c01b194a00cc947810d0cba0dd40528415033a030405190d302021c0c85b86d9029d030600d803306ea0294652810d05c62f549478c71186a31440b68103052e111437b863b13c2048c09b80bd01c603045c04103888a20dc41e40c186fe118410e88bd118e1fe4421914b049a0b9c1188103065a061c0c980c11d41067636e828705c105b632e810d05c62f549478415014a0dd4638830f0e0619fc2f88ca1026e0c7416b90b7029f464c0878086826f11140b480fd061a0932019cca503d230d49478c7108ba3034172835f089218ec37d82e317aa087409b8b81006622741828f45104a1d0c1be837f22963144118840d03060ecc20f830b00a104de224863b0df604dc628840d0eee02f41828f450e860df43e9413788921bec1bf8f45109a02f44649195107a1d2464e40a3881a0dd405280a30201030606092d0823306740d380188187112c3a4822d113e20f205dc2ed017500ce60680cb1701006e019814f018604642f4801a80cb224c8528520803717d400d8b29143e2cb428c8653022a2b1c12d8ad90c0625cc0f581a50ede2bfc0d981950a9615542fd8215163e129c38b401b8bea006c032861f0c761bdc09b8a27165e2b3c19b8b04826f19544b981eb0ede14c428c861f0c06119c03280510aaa152c36e85fb0f0605b410a84a708fa3b1422781368037025c00d827b08d2194c29881eb034a1bdc1dc82ab0c6a07a402882f506c22ae455e8abf05f2193423080ff0e92431418a43618c6a096c5688337818e1d2418a8301913e224a17ccab9038e2b0217ac1b3239a285c1348f710e921a9c7b9401b906a409c08a80bd0306289c597863b0dee16142fd817b05ea006c65f42ab95b6288412d8ac884f7289c567825b15c104de5728ac51642496c57e4119a39e030a08bc5fd02221a0c30a86271fb1030e58a814f0066030c08c8137163a286c2b5890f24e6045c93986d509e21dbc2fa80fb08ea243c028854b0aaa1b742fd8213042a129c7624137829e00cc06182ab02332c7456a8b1504f6090c22b90bb09e217ec2fa81e90bd22c1c0f2817b162e04dc08c8097038e125c37b8fe90632401213dcb1d162a1bdc2fa8b1709e22c1c56a8b150af642442f485fb163207940bd81c70ace125c80785292001030e0a7827b05f2195458e8ae314360d8c58a856b0dee19dc48784750186462c57740c386560dec06190e285f309ec155c2e3163909ee0a7827b162a19dc37b8ae315aa) (q (ReplayFast.packedGroup 6 0x30c22f8037164a0124044863f08d246ac65882b50706316a050c04901120254552863f03962f7c01b8b25047230e42308cb5217232c415a834b18b500de050817b03a6462c01b82188143425c1bc8373014201240c280f70cee049c77c40a1835e075484b822f002101260508257009244fc0ea4141810605043bc4257992202860d7804980923244050822f834a32d2050c0490141075604a8aa4814302846484049a446095c649835d083e3c7c215922304ae0a64232817b03aa12040248367024e0c84165872920890126024878b045d0d9e3c5907086bb488c12b835d08a20a6441a847f03ab0d6c05e817b006a32ac55381d517c10d769118c9304af191410f878f022a194c12b8a930cce1e8c3d081b10e32152c29e8755003630c44878631179a160c2e480ff231a025a093c6f70df2303a072c57301ca36640938670867306bc00d42498ca6133a0d0c1a1164906a665a85f5195e324c6598339164e08640d480890c6e32d432282991e02450c5f0818301862864326845f12d20d9c124850f18ba1d541f38743069f424c3c682c7111906a610c8339164e32cc649834f18ba187c5f081a9239e2a9a1a7ccb502a21fc443f82150bea32ba0d4c1bf0c9a17bc61d88550ff61f7c2f78c3b08c2100c4018863182a060c1b981a8843332d40bd865506722c9c6598c93053217d430f8089195e317412f8215154e220c26782190fee32ac80f8c14867317fc65a430199160c045e6416f945e05bc5b5414982920e52155c2ab0672292a149ce611f5213247d84025804a03040fb829285472f4c12c8b7e830b0d3c0c24089971a2e2c1518ac507322da4222835d171213c42fa80c3170e02241bf83e9042a1d248594399971a06945bc435d971a17945bc42a38bfe2e2a061cc6906ba31d41518c7b039605ec63e8115034a17d45b98c49018631da1aec1af18f50a8e63d8a8718d20a8c0bd829916e6097c2ff8b08854731a463d82a316e6045463e42a3950e18fc1cc8c2b073a300c062835d05ca1be4151439d98d2255463e439983d231f21cbc227011233521afc2e506be21721c8cab70722069454d439181422a6a1c5c28306390956322924b228a33c40348254870b1124606437d80be225415741d783da089c0c681d683a3074433742f7a16e197427d857509c20bdc2ad437786ee07d40f88f7c86ef3f1c0fd8f6a86e31c9480b436b8bea129a159c2b306ee31fa1b4c1f51cc50d8e2a981b284730fe4232837108f2108c11c4361a1ce1c7c87440e981d20e2c0f142c38c8613ec161434f85e60d3c51980c517090abe35d88ac83370abc0cd8b66869f05bc5194343953a0cfe12f8b8286771904335433799e23c0a19ad0f121ee1314754411b812a046a0b7c0c70192040208dc0331536028408d85e50669046e01985f102de0a6455b923d0235019631b819100c90cd6019816e832f32346188b79179a063c2308c8f16f219340cb431d88a60e143a683b084fb09f45e741938b5e064a187cfcb061e3a2a18ac261010d0c3e0f88f82861b3f240f88f8085df4a3c65242b386ee06f45f1427d84b22dea0bbc25902ed096e762825b0992130c75e425b9d6a131c884423f986a11845ea42358c321882105c18d04b2218a101cc0d06be30d2019c2790065072e1718279192506862788b26826315ec0984197837e218a09dc53f0de904065ad8101166e2d645a7847502760f9c23e844d169613c45a683e9032d04ee5ac813b032f17fc55d413b96b22d3c0808b370daa06942fa84f116ae2d2c5aa8b4d088a1d241bf8215032242ca080c101157617fc5ac410196b62d3c2f28b5702760404515413b96b2194c5a784cf0bea06945a98b5507ae2d2a080cb590ca607ac5a6864d04ba46e43fe87b9038e25e43aa916d0bea2d5206fc56b0a65026e1b68379006a025453a407d89f615cc32880b900fa157a01ac37906e60db401a809b01be2e740d78a551692096c33b8bf105de040206fc03506e60db404d837901be2fd2072c5730c86080c26e40df8c06295428c854b035e039433b80f717e215ac1778f1a81370db41b98035022a2fd201ac37906e60db437c809b01be20d408a81af14ee2edc2fd85ff0cee006c1c98c3b04ba00d206fc36d06e60de404d865101be29dc52081eb0bca29ac04b864d0bea28b45388197142a426c0d7820a81bf0db41b9837901361be40d780df0cee04042fa813b034a2edc12d8b648277068412d825d0bfe2af204dc6510df2180c14c84670cb606bc388867701ee04ec28c834f0a9615540e590290c82082c06f8f0d1e323c6c2b6809a841728b45348a6f24b629c209dc29914ee2d9461385f501be04ec61f41a197622ce409d8bac824f1e6c31380b8824b049c7458ef9024a3cd2041c67501050566321911e820306bc07b8ef901cb1be437b8bf081bf03145b285e90bea17fc0d2809716be2af41078b5c8183009406084171ccd03060ff8f671ec102ee37c82b2814b1be45a940a38dee1be45d140879a5234ac66481f11a8d01961f4837f0e920ffa029c05300ca3a2c0fe8e6280cb07fc1008f82803b427c2f8837501820074032810d194900761ba80a50be2427c20a80e508a618041418101081e12f435e820b0146037c381801d02b2021c32e8ca4803b05c411f801d017503060d080a501c6115c060823484e7) (ReplayFast.packedGroup 6 0xd20cbc4c30069064e258803482a7034c0a941918f1e2a720c2c165064902a60f680a882ff017c15741318412064a08dc131023505ee2ec81da82df07bc0fe8ff682a319149258041115d053e2f4801082932034024413d8cda2572094c6f71681049e04a839081e317d433286631e85039e14c85e922860792042c0850069038e31a82d481af19dc15580a31df103461398361050102fe0a4816e8153087c1108093a416291c12c8a30811307f40fb8f6e80f741b4392904280cb022401a40518ace00d2019d071208a1cac834401f806a0a4c7828716803b002c00786af03c5004604a8391003a007c2058010803f02541c880f1194a007c922828d003a00cc03281e502fe1e2c0284065882a0072028c3711fdd007e00e8789003e01ec00e8095072203c420080d1082a2c6c2058ca5006601440f2817f203207a40788095072200cc11f82030f2e2f546288ca10e920ad464e834d1701014639480f10bc6314464e844500c9007e03d801d012a0e44078840b002232943c386dd0596007c0288095072203c465284730bb6080a00fc6c30dca45ec1b2801f01ce07748bb841f07b101ee00e8095072203c420080d1082a2c6c0198bd5037a01ec3c5840b18a2004420a8401017e3fbc74f82a902f23e540c885e3193901ee00e8095072203c420080d1082a2c6c0198bd5037a102c0088ca500fe035c3c580bf1fde1774927807b01521aac33780930ead035e00e878b003a02541c880f1080210542058011194a00cc87380bf235603c404a83910df21bdc6068c9701ce0bd2068c0f118e102fe0f2817f1fdd024e2a1857d0a4604f401a408b8d52476a03dc27b053500760788ca503d203c404a839100662f540a78c71003a303437c8385194a080c61a807b051a32840e3865d09c21e7404986770372022c016409385ca087427d85750ab2498c07e810f0252093425f8723041a1b7c87e407b81e200746068c3505ca080c04a839100662f540a78c7108be1be41c2821d194a1c3c32e871300f61da40168ca10dba071c09480fd011619dc68a857505ee1c3416e84df07c5022e5ea87691942193436e875501160044145830b0e9e1acc24a85af193a18dc2c2830501a2170a045cff10fd208c41dc407b8e1e02541c880bf013201ec86b83c3077e0d0203dc01100f61b744ae401d81e2329400e81e91869007604a839106ea03c40198bd5194a0cac04580e3012631449478c71003a035c58d81bd07d2049c14f832305ea0a1c0284127851a07947f387251ff9024e04a8391194a038c10f83750f1e0a0c150917304ea0ac418e81dd033e06ac21586e908761d3c11e802d01261b3c3cf408b81e202541c8803317aa11841ba8ca5170218fc0bd8b1b053a054481e818518a24a3c63881bd1f820ee40f2808b024e46aa0c2c2b507d2328485c8c7082a303c404a8391006605ec14e8b1b1702112c5ea846106ea08746528729030a1fec10882ef194231c414691ab037a049c1228c51065a1fd40a84185889618fc3ef88bf02a21e640d38c5082f7025400e839080f7014403d87630e9a1cf4163878c829f03c4177412785060dd4214842b0bb631640e8410d88be06f410540f1812a473c1c840d383da066a063c18d031e2ff2061cfa120aa07ec75740a1a2b2094c37a80a100261f52050c38d0ede03c2044c335167e3a9426390ee809313dc12d8034806f125c01ac035006e13646474037806a324c64884f1014214042dd8037006a324464980490112030c0638bcd0602207454987fb0fbe1dc4603810d0bea065c2ff8b12818f00d464980c705c62a4a063c035192611d40508037009202242258c910666031c3f987dd231630c40e4849c814300d46458035192215cc3219029192500de01a8c9302f6162493985d51922194c02480370cce045c2ff8212806f00d46488c930ca615c429b817a806b028401a817b04f200dc19c803502f617d430f8185012e0124044825f154229ec3a4821511061efc13880c309e2086201ac0a101a600d401b80490112187c09340d381a600d4050803700920224093c5f5072d034e3528127029e101c0508049011200d427780bd19aa060c2268037043606a400d8b27164228740d086430ca614c423485e5236e1d9c31780c322aa025c57280d3103a19342c2826304da09943fd82f10c1d06a60a78049011200d434c8caf154211a4401915506e630420a7c5f50141049e01a80a1006e01240448ad70d3208ba01ac127014207543f8887f0fe6208c3f687f9009202240eb85bb03a6053c5dd844b08ce25cc2fa81bb18ae0a3c16d83e70f2a11f4240844f17f2012404491cf006a29ec0629134829f02843f687f903ae16ec0e987f110fe187c0e584070b7617bc5d7814f17420dcc141889a829f0124044844b0fe6208c37c814f226a2f640d480c5049229220e5c04901121d0c3a881ca83af02842f4835083ab1fb43fc80a1030a075c11c81d303aa1d242fa8cac83a720740e94239806e2c8c40e81a10185075e0508185006e012404481d7164617d417c8b2083af02840c2838f006e0124044823912e606a466c80c30ede19241f481d6847302843f8887f030a2f7410a822f8bea2f6a0eac7f110660124044827103a7030c27881a883970b6c5ed41858bd20282093c0a1006e0ce2050ccb5012a2a940e58bdf0142))))) (q (q (q (ReplayFast.packedGroup 6 0x31430180fd01f6006c84e85a3089e29c40f48a6081f704340d281370722055c06282210f1e194c07d8a7f044e07b40c683e90366199432485fb00a23e6a0abc5f5072104de0a7811d08be0694086863d026e006c12c82b502ae1fec3ef877112aa295a09bc1a5044e06dc0bb845f08d20e4410d810d212e42742fa844f14fe298433d837f019604dc04d4177829e047422f839102ee17fc00d410d821a29f454a81a51559043608682658036077e2ff8390821b077c5258391155a13c40a78a89023a19340868a35022a2a520efc39103be2a242788aac83bf099453e81df00360fa41bf8a95053228d41c885f5029e2aa404b8215215a1b82132c61f1529077e54a8aad03be0fc452f41df872211d40d88a350436112c4228a8924a603f454a851921361c3c53e837f0b460d7c5374173809605ca0ecc899255107560428e7e838b01ac14741ad8f163a020c4ccf1031106762fd85e90efe23642fd816a82871af413240eb8722459400d9027035a20d408a829914a62ab455885e92126039c2fd8097028600dc0df86f7038a4012015c02b07c9038673f81df207d036e0ce81d481433a940fd8f9680ab191432a80eb01b6147402a817903b20384050429384be2dea147c0ab0bc21dba127ce591f32066c7cb424d8a821e9211cd0fb033643d2116d0b51d26066c85741d583aa444a0efc19b04990756891819b1d8d074e73a819b201506f6807906b03ea3b1a0cec19d032e068475b419da216069c75f415b97a606f4637407d802217d4008922300fa05bc0ad814f06f20a8c5bf815b029e0de465180110bf6056c1ba814f06f2302c64d816f06aa1fc43f5844700fa2f4c0f684f118de07940de81df051e313c1f381af033a07520e7d0fd21e6069c755416982d241a418681a10ba6418a0b4c1fb03ea3ec47b781a10ba63eba0b3c1a720b5059680681a72005058680a81f520e1018e322806282b70a5c1278161002217ec2fa837503a60a5c33b816f039e06fc2dd807d02b605940f68fcb0042216c8de805282cb05bc0f6807d002205a40a1819f1f9608b408d415b82c200442fd837503a60a5c33b815b02de073c0df85bb03da01f41bc829302d249440a1819f02ca059c0288c9882cf444c763900f033608b48914161802217ec2fa837503a60a5c33b816f039e01f41bc816102ce0814928829b053a096413e823900a2444a14ec2d320e10a6e1278297835e0042149c15b02de073c1bc825917050a363c5829682b7004432984cf03a60a342dd807d02de07b400884f103ca076c0e781bf06f20dd433b824f1f9617ec12c815b04721eb4802428d802219149288165205107561278ffb02de0de435b90051f960964100823903aa39d20e9c28b06f205bc0e78011037e16ec14685f503a62e0a146c16f03da01f41bc80110ca613c40ed84cf03ca06cc069815b1ec10a2e911801083ab004403e816105a6492c2db901483a70de40b780d3037e1934008825910c6335422f87f103a621fc10a8c9f09e231b20e9c16f06f20dd40088b6717ee314c12c844709e2076c6238c4d2372478467741cf839e074c03e837900222cf4322925102ca40a45eb41d380fa0de45eb837900fa16ec0b781ed002213c40ed81e5068a07540c781d30bf601f40ea80110ca60de41ba8b9f0df2133c33b8bcf0f5a00dc80241dd8336401a0e9c0110ca60de403e8375173e1be40e98f70839f01f40ed81d502de01f41bc8375173e073c5dc41db8bea00420b7c0110bfe095a046c64303b613740668083001612fc046416ba00640240cd8e72814f029c8928ec9033644520afd12f034e3b32088c11121fd046e745905d03364192088cead034e43d207cc6970d3a444a053c0a7221a068475c40a7834e077203ec0110af6046c008815f05c601f432a81170ccd01f600885b1085e01f418d81110bfa029c2f3816b03d60dd400e838d01f1057e0af8105820a00420adc37906ea004433b824f050e056c0b092bd249609f41438167059e029c028816f1f65029608086fb0149093e1bc8375049d0a1e187828703f607bc73a428786d23dc2140ceb703f64172063c0c7020109ee20f91b084eb0fdc198427383aa09645be426d9fb608140b942658c5a0f441f54263a0d2416c0cb906284b71ce43c6407d8ca208848c5811100fa4aaa12bc3390021093686f879521b901f62b984fb24c60b0c03e88590b9e1b2a124d2670b66476c0b9424586722cd211fc41f0fc908f61cd8fb484732df401b8b7a84631e2c735422f9d76065c761421da22e449c0cd8eca8433084c74441dd9d82065c764414985be0b8435e8148807f00fc02181dc841740e41054213a0b6066c83142118ae60042106c57b0021082e35e83e0841317c409a4203802217a42ab415f8022191432a816502be140a0f5c5ff0021070e12c81c283d30dfc220835e83b70ba46cc41d78bea17ec861418b80421e6c0c541cb806e03165e88be712aa2e940ea8a4d17ca04545a180c50436194c0f58bc70396104424081a501362ef422e837f0df204da0ead1cf17a1074e267867683a31b343d241cb8896112408040e3806e00d4071886881f749cc07d8589121e05ec90240d781ee035a06fc44b01bd072659d87491685071e14480d0806b133401a41ab8ad200d20d4c56d0069069e26480348343131c01a419b898a) (ReplayFast.packedGroup 6 0x2242768f6882033da40fb8f7a811302247c0408180de0202055cfaf032e3ea204cc1ed22560264768819b0342446c89980b7000a07d40fd901b1f7204c42d7804f02f20b444574099a2560264055820d2266065c88d804503b6430a055c099225607b4055911b032e44cc0028101203601ac0908cf11f72070c78e81fd0452440c16790eb027e28c420183f9038a09a2080c005037607bc0fb8fb922060c5c16782bd00d243ac8688f5d255604cc19782411482291c11f83028157011486184f50b5e406c1558fb8813344ac0f681012266065c88d80450552406c04c80ab11ba01b47ae90d10d8200140fb82412206201416790ea813344ac0809133054e0262155c1ef00090aa60809133032e446c022809909ea0a9e03e872b21d5040604c81ed041a0014153911b0552406c090806b09ea3ee4678804303fa3c740e190c7220608a417f82cf066e0402154c005041a07bc0fb8fb922060c5c15e82cf059201a486890eb218e0f247ae42a7813249943ca913c845f10b4212847d0151087610e822f034e068488742a5881606ca151c113033e168408b42a1a252066c766429f85420a7c87342a1853e1c9489b429f8e3a1ca4874429d8926045a016c02d114109e6200876e84b3076c0a7862b0c5203c42498024822f18c4001c42700050376072811701a500760f6807d003a09e420c81e4803b07b40ed81730516007414b8117237a07949478ca319322f5c5c180dd193d029618a801a8147028c12c80a4853703bc33b429983fa397a149cfb103fa43f213bd00d0a16400a139ceeb1dde065c776427184e609c413e80371f4e07bc8004181830209da147c293021909de2a2854122d1055e03c854502ad09c6152827c848701f42ab803b02e1024e049824284cb420c2319156839741c493a81cb223108f64c8817e82b30a9c11e401182b2004202ac0550021058e0b18010838b0714008419d833a00420ebc1d70021039e073801082a3054400840f181e2004212ad1e90021092619d8010848b0b0c008423b84aa004211ac235002103360668010845740a400840b981720042113c4710021086e8138010841f260c00841e98ce200420efc8350021070e92580108363466c008419f8cc600420c8c5e1002105b62fb8010828f17ac00841198ca20042089c6410021039632a801081a7199c00840b78cca0042059c64500210236321801081070f0c1374081802215fc0db80812336020c0aa808c80b700442bf81b70ca2190c03e811300b6051a046c6270ce1020e008864324ce055405c4081802215fc321807d0ca2020c05c81550102051412440838022194403780cf004e0512031c01109f615cc3218651011a03943cd82e901060f2a018c4dd0021008e052825f0cf5000e00880310022000c01185ff0bea10bc13b81b30f1e2c743c7833f01a634b2018c42f04ee15ec0c8402b8bf60042001c0110046000c217843523f21afc2bd80110bfe17d444c85fb0f1e0c5c0c88b1d0f1e0cfc0428cca80470044217802322ca02dc8fc801122ca186c8a2819f0bd202cc2fd823b008e1e3c651802b17ae01f485183ef00c606fc33b80311aa21ca46b04031802217a4001842f086a01dc42d81e5006208aa059c0110c4610bc05982530cb6079a015c78f03222f5c042825d005613d466540b78f1e0912011c0110bea00442fd8022805706fc12e8d4880470044311842f0c3608ec8a28047041a06c49138253036a00340c180030f2610e43c884350bd2025c01186bd1e0a189c25f85450ae60d6433a86d10512256400d875300561e3419083e7016e02541848d5c816f1e3c0c88bd7023205b405b40238022186c11d82d10c4610bc8a28047041a06c49138253036a0c5c04b80230672420c23e847f0f160254184816a80471e3c011824519c21e3c0428a9c80471e4c21a8629004506de1fa8010835f05b454e41a3a14e00420b9d189002105760ae801082db09745eb41578a824982028c1a900a204320a6d0bb0021050603e8170824f1d941c441239e0a002c28f411d88b2045603e804502e503ee0cb8e6e812b0d6c07d8123012a20d405e816d0672049c04b811501fe026a08ac09502da0474093809b06e60ce40918097106a02f408a80fb08a20a6484180e708222f2c0a081af0725050609b8e6b0bea03140a681570efa05040c6ce770f2a39d20abc78d0e862eac31b8310829b1dfc15d8e79078639a209bc1c11795049e2f4809481ff03fc12e814d10a904762fd809481f7048c093812301f606c419c40fb8bf6021206fc25f01bd03de1c885f501f604dc07b8a79151604340ab801b0dee083c0a7811c82af03ec09b80f714f22a2c086841324b629642278ce3152103de0ef8137044e06cc134839109e20434841844f01ee19ec33b82eb1dcd04de1a583910c3e03ec5458a45026e006c12c86990fda22145488531029e1d5408e83090c9a45b209bd09b152103ee1c885f5026e03ec558413784ca055c30f80fb026d055e0ef801b02ae03ec086909306e6026c53381c314a505de7e282011cd9055e0ef80fb003604de5428749088604340d1827081f70eec113810d034a04dc07d81571486496c4aa8a3e82af165c1c884690a32194c30189730cb617fc1d581b3029e1dbc2a585fb11720dac00f40fb826e06941c885190e1e11a410d815714fe)) (q (ReplayFast.packedGroup 6 0x6cc0a7802b008e03cc240825701361fa415d878d0146031e1088266814700ac0f5821902be07f40fd865e813708440068003016e067c0a781eb03b6026c5088467023614fc249817b07121bd204dc1db03d6053c015800d008e03cc073820d04ae00840f284a708c60994089877f043101fe0a781eb0c3e0d2c0f240478902083415c8160801b120410681eb00560a5c00682c506e60e4c0ef80a3008e060c22686bf08521c42023c20d03b607ac015814f04ae0a5c006848106e60e4c0ef809b00fe145c1ad8097014609a406383570c22032406f80ff039100360ed81eb0056095c14b8481041a009409e81df012a011c075810d001a061437b8010827b00ac0ed81eb029e095c14b80250006083405681b3089a069423e8429085610b40b3816d027a0eb43a680f109fa1c0c19380bb817600420b6c16703d6095c01281db069e06ca094c25d04be04a20b4c6f70219059e0f5814f04ae00940ed81b3041a025c0d2834b113200ac14b87ad0a2e04dc0ce40d7843611440da818881471204106802b03d60dcc0ed81d9029e025c0f5851704ae084433b80d70112028c7cf40d79ec206fc06b4165830e420a0b0c0b7033e13d4014802104ca05ec08d415f804a03cc127821904023982079c00304c203ca0abc0ab03e6400a09bc1bf026d051e0a381448293457c3c64147828e19640f881ff03423fd20a3c1451d5607cc73941459cc23ebc0d08fb082830a5c02ec01b00a70144029805c8217075c294810a827f04642ac41398c6204ce45a817b0f1902ae0558fb08263059473940fb81f639b2096c3810d7a20ac46d412582ce41a2091c1a12019046e1108a110a7e045a089c47d089e19dc011c023002104460548d6c8217008407280d2821343f4879819721f103de106807d0291036e1068115253d016e087805a815f0a4c02090fd052607dc913900c80bb3aa414c8e8680a7014c7cd82011efd014e0fd81ff209d004e74680c303fa3992008c01300ba004402980da80bb004c0088ecd225e068489440138022004c057813100ba08440ab4057800602dc0cf8e3d009e16bc292851b05ae045c33c805702fa051c2ca405da0e202dc0cf805d03da07ec7db8e3d0b5e149428d8057022d02be0f580530022046c00980af01db084400d40af84021e2c11c406181ee28a2029caf103d61e2c029825680b31a8c10884a480273394106805d033e02dc745821103d6006c76680130a7a152c3c586310f0a3ab4029814f03b609640fb817d0e7e39d4930800b113206d445787c91a35004e766821103d6006c05b819f00223b4c02c856300c21e2c02e8ce50c623a2c756805303ee05f42a98e750b9601c42498013068e078c15d846d024d01867698059042207ac00d8ecd01da3adc0cf8ce5041a017408680370f16014c2a98a9723ca2ac202cc011042207ac00d8ecd01da3adc745805903a607dc34940599d9a14fc72880111d7e1c9475080591c9e0494057806105763a6a030c061067a1db408440599d9a13fc29f821103d6006c728801100b21c94750817901da3adc10682c7008e02d4116801905e601dc11e8e9a81fb02dc0cf863105461b2c33c84a480273a8409c813300263942076caf100b31e2c0294057809e05f445787148023004402b805901da3b32079c0b701e503b605b805d1c5603b4079c079027e07140f6818081db41c4076812d0a8a3d6a076c161041a12540188545021a006c955816d0395016602b815f0021015e07980ed00ba01643638ce5049a39d42a28e510a8614ec1068011092a00c402b814f1d164aac0f5878b0efe1af404b824100360f8409b40f38022125401880f3010a055a079c05d00b214ec2a180ed00ae004410684950062043401b81db1561015e08c88a103721b7402b40ed816e01660088495006205cc08980591d8e06a474580110ac239d40768e51029e00ea076c0fd04824aac06280370282043202cc011092a00c40d38561037a055a018c08d0422447a008c05d00b203b4108801109f6046404681450b9a00c2076c0ed00b338ac6ff86a300b103b602e81110a7603cc107805d021642c42a285430d7a04d409181e101d903ce08880f302af07ac00d411182ae06ec88c8561200a07ac00d81f90f1604420abc119037601740bf819104921eb481b816902ad064602e813502261dd20bfd0b10a9e15340c886bd026a048c2d68e3d01db43047ad9137219e44e47db817f22ba03b20c8c1bb097620840c88e3d02ae40dc7db81f1202906ee0dd8eb68217042c08c853b0b49078608c853b0b6906ee0dd85d303c238f4143815683c306ec2e38ce500ba09120ddcce500ba06ec35e8e9b19ca01748588e3d026a3a4c73181130b5a168408c852b1daa18c472880ed0a9a201c1be8ed2838b046429d8116837700c42d08244806300c4122804b253e19e433a81e10b29055e00d816d041104fe05b819f230e14ec1088117003605b424940f3816e37fc02e81ed01e60a040ab8faa82630a8488c40f3a00a41740fa8eb6819713ac10240898056006c10081f71ca606ec7b581311eda083405b808901e603bc1c94089803607dc1008e5303763dac0988f6d041a067c1f380cb05a60222065cedf0386006c7b28481027e024c1478a312556094c06588dd083e10ac1428a5a8377006c0fb82011ca6080c0444131832e) (ReplayFast.packedGroup 6 0x21414a40478442087c1834043800e004c006802b005e00e410c878502f2000c05b819f041a07ac00d8009029e076c021821f007e045c07880110e7e011c0da916903c6023c08f867b02560dec0ea40478f9234bc22a89371162346c9304043800e004c006802b005e00e410c87850efe05e405b819f041a00240a781eb03b622640d9916903c6079c1b787c9023e09d433b812b01c100e60048007041a07ac00d80a9002600bc0a780b703b6010c01c820d0a7e13fc930800b00ee22640da88b1153e03d2021c009000e08340f5801b0152004c017802b007e00440218045810a05a2021c02b000e00bc0098009041a07ac00d80a9007e00443c28003016e067c0a781db0e3a1ca40228ea31db20b1c2a5853d24c2045c0788899036a1cfc8a9403f8006053c34f83cf0e061b9c0784013800e00bc004820d016e07ac00d800d0056076c01f87850efe010c00981fd0402399472d804505360d9414788a1006e327a022c02b0089004e02181eb0056003400d8007005e00fc3c2814f041a025c02381ff00263a1474181930efe0014399839f0e9622ac3db88a7112a07ac00d81ff07a6024473d82b71cf9010e0f5802b001a006c003802f007e010c825904d033606b2021c007005e07ac00d802b001a00fc3c280c30012093c3bf81db0142166402183650089010e4508c9e807f08640af81fb03fa3aaa017c20d0056053c0f584f5001e00849418221005e14fc01cc003016e067c0a781db0266045a017c14f03d600ac10684f5004208840079283005211b405b819f03b60b04093853f0539001e0f5801b001a00ac0a7804b00d6016427a8029024233c4021802108da070c031806d0f0a1dfc169802f058201441ee8007007200fc0ac80bf1dc901b605581fd04c500e60f5801b0056076c0fe835704c600e4169836500f5018e01581eb001a00240ed810900b600bc0a9405b9f363e5c0cb8f9880b307ac00d802b029e0072025c04b001a012411a8365027d012e015800d00921e1405380458f2a0042017c77f0f0a0a3409782b704f5009e0919008801b009c015814f03d6076c0068057008a00bc108801b040a0092017c003016e067c010929f094e19e428d802e808b003400180b7033e009c015814f03b60114236825322c6012c02c851b02710166001853f01f9012e01581db00b10116006802b03b601640f5802b001a08340cf804b008a085a025c00d0056076c406814f03d60b74170804b00b64aac3b787e90291016e25a80c70f19012e1a482268077012c02781c2801b07ac006802b007601140278140807700ac0ed8297094d00c612b81bf17ad003603e802b03b609b4046822b022a430c06d811d001a0344915805b0171009e01581db101a00240a781eb0442089410f82230af200c40f2802700c6024c1068115003201b401d4027829e08840f5803103ca189430e800d0012009c02f80d280e701f416c4063844207942128433075e351c6958d65039a35b202fc21f0442083404b80931a8e05d46b940278056076c406877f00be009c16e405f8efe07ac2bc91c904ad00c611182210056076c406814f03d600c401082e703c6116403b82dc806307ac2bc800d0056076c49a8031004e00ee04382568063002c03980b9094d00360a781db00561af4067880d001a3c1416e400d8056076c406814f019e1af4005845905b90026015814f03b63f84004805f0d7a00c43b980311fc2002403f800d0056018c098403180be3f84004807f001a07ac0a782570056076c3bf803b1e0a0d4c018815d113100c67f0821b0cb200c4028406380be12047f0800900fe145c00681eb029e095c01581db012e018c18480950352196444c81370c4e4792031c02b029e017c35e8fe1001201fc00681eb04ae076c231914302860f841ed8935036610d41c3865924820914028405f9fc2002403f8517001a07ac0a782570056076c03180490efe0d4c10e809700be026c09b91430625026e04d900103ba39c204dc0fb0342069c7ff405f80ca196402f809b03fe03ea02fc1f900bd018e7f0800900fe145c00681eb029e095c01581db101a018c3bf8af1051a0d4c10d8659012e02bc04d813708c60bf204dcf6b0342394a031c02b03b620347f0800900fe00340f5814f04ae051c02788b7253e1e340319143049609aa031c1b323e611346674031801611647f080cd03d200c43cd90410559017e2de81f31cb90026240802b03d601fc006814f04ae076c1b982d30012017c1768063014640e40ca878d0d0208da031c02b03b6032c02280cc80bf02cc06b4009801a05740a78097071e01fc28b802b03d60db4058800d058a002416983730572026c12b81db05da076435c830b01be0d4c8ed81951dc6018c35a860b00a203e413f8137100e3fdc8098fe31e52225402f91fe81bf01fc00681eb04ae00ac0ed830b23b602ac08481f302ae4034064c1972011026e03f809a815f06a413440a3836602ac084826903e606a4806409b89020ae40b2407f801a07ac0a782570056076c04d807f01460394233848101a611f403e808d00a21084014820510560b4c0578262814700840f282fb09e9026e0f580e7001a00ac0a781db046a120403f807d0366017404680d301ca0794841844f031606c40858534808f3dec7be819b1ca90036240836d03d6003407381db00fe))) (q (q (ReplayFast.packedGroup 6 0xd0c00d4003800a07ac00a800301da009400e80070c92076c01582d1038608341a1401d800e00ac0a781eb03b60ff400e8516804b00ac0ed809f05a207ac10680110386095c1088023825205a2001c20d000a005401280b7033e001c3c487830f1600ac0a781eb03b6000c01f80ef0386068c12b8421013200bc0118021016a045c24980e900e202e468d402f883e067c1068007029e07ac06a865b080201540b1400383d6095c00a8005041a001c3c4878b005607ac0ed800301261924014802f0062063c5c140319cc2066c7d4402f9f5e07ec76085991d6500a654b825f1729000e00387830f1600ac04c820d000a005400180b7033e053c0f583fd012e00a4011c02306ee40240f78e5c80530794508846702750096003814f03d6088410f809304ae0ff40f28d28802b001c3c5802b03d60054106814f012e00143c181db081610040da8257040e0264011900903ea3af2011c5bd02d500562bc8056801b001c01581eb03b6102c0064005800e1e0c002820d0f16053c00a80971f9216f48314015841a001c3c5802b029e07ac0ed80130432005400ec0b7033e1dbc0f2929f094e088433c851b0539005620080068027001c015814f080200a2006c1b52551001e14b8006801301bc0408cf10361001e00680090056053c0f581db0036001c35e801d0026005405b8041004640e4037819504161e3434086750ea600bc01881f3004a0402018c01b20a207bc7ce402fa5520eb4039402583ee00141e2826e8047073c0fc81f71d110056011801d0026001c0f5801b001200ac0a78173041a00bc0188015004900be00d820d012e082c2a2802e804b05cc106801d0026001c0f5801b0012009401e8031822208bc0fc8cc8805b00c46514023800606da00ec007005607ac079801d036e00b200ec02b000e15840a781db006a008c00e80f700a100d6003802b104219d48c381db07a215843c68753029e1af4141801d05b9008e059802b03d6001c0798561029e208400d81db0c16007407b802320d10076015814f000e07440f580f30ac2208433a918703b60f443c687530c2a006c2518067025a11b400e80b0805b00ac003811903b6461c24981eb04c214ac31884ff005a00ac0f5800701e615840a781d1104200d494284f4806b01f40e3402d805607ac00380f30ac2053c03c86bd0036076c07b82dd00a605e402680188027001c0f5801b0056053c0ed8013005a155c7828041008600d410f88990181010e0018d59034e331a020c02b029e001c782855703d6076c05980b71132090c02e4035805a04640698015800e00ac0a78f05002a155c3c281eb0036076c10680250a76071444c81b501e21cfc22a902b12b100b600381eb00360034015802d026208340128035007b000c05b819f029e076c29d81c501e205f4920825a806b08bc6a3402d8056001c0a7806f0c4e082c81c80130d7a3fe4450802b03b63f9480d83c3190600dc6404013800e00347f99003029e07ac00d855702ed001e006802b000e004c016803501360b4c01e90010e5a3fa201ec02b000e004c01a802d001a026c1698041007a1dfc00481db05820f84396901301063f8a020cfed032e3faa01ecff71fea065c7f94035805a1dfc3c28013000e07ac00d80090056053c0ed803d020a00fc0df8345018a2f3c15f8585006e18d401a8881042a167418f8bb8806b21b41458a470356021401a403f8516025a01ec007029e00f401f85fd012d00fe0f5802b001a006c0038013005a1e1401e80410012076c01f40418f0a0034004802b03d6076c0c181f302a6040c032403f80360704072803f048e09bc6368c6b16e2161431a8106807f039411081f7036e08d4129806500b60d8c166873c807b07ac00d8009007a06fc0218344807b07ac00d8009029e056c9478ca2805b004c006802b005a098a01cd00d0192400a016c00d002601240f580070056042401e8041003607dc00481190092006c11a80d304aa02cc46e81550bfa09cc13b827c8027001c0f5800d0056004c01c803f02d600b47fc803d803607f4044402d841a00ac0f58009003602a4001800d029e076c18b81d90082005400b81b500d24aac0a880f5071600f414880f109fa14f401681ae807f00e4004820d03d6006c00980a9000e00340158785008e009401f804b1fea3fcc0cd8230809708040c640478f0a002410681eb003602a401581db059a0b4c02381fd01120c5c0ec8041007e005400b81b502a214b407a40479fce1ca43928ffb06ca3ff201cc0130012053c1068097000e07ac00d81ef03ee07d4023877f009601642de80391f31016600480391f45012e75385bd1d61011e00981eb003607d40fb81ef000e00247ce8eab0073053c1068097037e0c5c01c80692556010e9478bd68073053c1068097062e01a4017d2ab0689004e004814f041a025c2b2800703d6006c006802b03b6004c0df802f0432414410981f31f020c5c0ec801700d24aac0a880c517ae02f494780e3056500be004814f041a025c0f5801b0026001c3bf805f000a16f482681f303f23df4742803f05820c5c83283e100d24aac37b82b28027001c00680090056076c7e28fc71f86066c7e48e670efe00141608fbf07c2020a003c1db03d6053c0098047007200340158007005e08643bf8785041a006c004803f0022010c29e88a1153a) (ReplayFast.packedGroup 4 0x3a2200ac19500120a22008c007029e07ac194400b8056053c00584bf052e0a22002c00302de0004003878b0056076c0028049218614a401d80d301ca000401580070f160124027814503b620343c48783029e07ac010800f0022101c1fe8353026e0662008c153005a16347ee400f804e39ca002c0030002001c3c5802b03b6022c13140038002001c3c4878b0056000c008879520e9000e16780328003076c0f5814f0056001c0018015016e0844000800f00320c641e78289029a12fc44c8017014a001200cc007001e07ac015800301e6151495582110036076c0a78015016e083400880190046087c077814d038a05f406c840b0369006601581db03d6053c0038003002a0044106821100361e2c0228e88801f001c3c180030a8622840f5802b0422076c0a780150cee02ea000c14f0056000c1088001000e005c25f85430f160a2414f4001805602dc00181db03d6053c00380150422067c000800f038a150c3c585950cf21a1c381829e801f089410f8223014a226400c40018a760844106800f001610fc25f81170cea19fc2b780010e0d005605b820d059e06541198681001e0274002c5950389000e05b820d000e00ac0f58005000600342088015012603bc0e1821107250056003820d005607ac0018411001a0014324823b0422)) (q (ReplayFast.packedGroup 3 0x7bc055400b8002001c3c5802b029e0124005801502e20a5c0878555038e12fa00ac1eb04ae001c2088001000607ac00a815d012500560018001000e19240828342801700ac00380010f1601240018789029e07ac0ed807d001604c400a8ecf02de07bc08c8173052e02cc04b81bf002e024c147864904a201d4014801f006e02b40a58e4a802f000c00381db080e145c030825f03910056003878b000200ac0058131000607ac0fa825680170004003878b009200ac0a781eb03b60044002807908161044082922702a6007a002c007029e07ac13c40038002001c3c5802b029e07ac0ed8003000a002c8618015024a) (q (ReplayFast.packedGroup 2 0x76c0058297026a129c3d68005028a07bc007400b8012076c14b80ca8013000c00080070f1600ac0a781eb0016002400680130822095c00a806f032a33c427081c3068500260f58257005600040a780dd0516004400b800b00060004003878b0056053c0f581db054a00540048270802f104400340158072) (ReplayFast.packedGroup 0 0x3d6095c00480030002001c3c5802b029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32245 : (runProg 6 (evenMask 217) (s32245,get4 s32245 0) p32245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h62 h64 h80 h84 h103 h108 h124 h126
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s32245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,Z7354,(R u1 Z3 1)⟩,⟨Z582,Z4599,Z582,Z582⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5443 u32 32),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6554,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z148,Z3712,Z7490,Z148⟩,⟨Z908,Z4832,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5679 u63 63),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6782 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z4050,(R Z7718 u52 52),Z314⟩,⟨Z1117,Z4985,Z1117,Z1117⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨Z2779,Z6949,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),(R Z4328 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1281 93),(R (R Z5143 u32 32) u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u120 120),(R Z6341 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3087 124),(R (R Z7196 u52 52) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,(R Z7399 u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4744,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5502 u48 48) u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6610,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3830,Z7514,(R u84 Z181 84)⟩,⟨(R Z960 u20 20),Z4861,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1756,(R (R Z5738 u32 32) u48 48),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6824,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z4094,(R Z7770 u52 52),Z347⟩,⟨Z1143,Z5014,Z1143,Z1143⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨(R u56 Z2844 56),Z7039,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z496,Z4388,Z496,Z496⟩,⟨Z1327,Z5212,Z1327,Z1327⟩,⟨(R u108 Z2164 108),Z6386,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3260 u128 128),Z7245,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R Z7425 u80 80),(R u65 Z63 65)⟩,⟨Z729,Z4770,Z729,Z729⟩,⟨(R u29 Z1505 29),(R Z5572 u48 48),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6684,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3875,(R Z7552 u52 52),Z255⟩,⟨(R u84 Z1025 84),Z4909,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6853,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z368,(R Z4148 u32 32),Z7846,Z368⟩,⟨Z1170,Z5064,Z1170,Z1170⟩,⟨(R u103 Z2008 103),(R Z6212 u52 52),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2942,Z7087,Z2942,Z2942⟩⟩,⟨⟨Z522,Z4487,Z522,Z522⟩,⟨Z1368,(R Z5247 u32 32),Z1368,Z1368⟩,⟨(R Z2211 u44 44),Z6450,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3351,(R Z7295 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R Z7453 u80 80),(R u1 Z101 1)⟩,⟨(R Z798 u32 32),Z4806,(R Z798 u32 32),(R Z798 u32 32)⟩,⟨(R u29 Z1567 29),Z5619,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),(R Z6758 u52 52),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z286,Z4002,(R Z7661 u52 52),Z286⟩,⟨(R u84 Z1041 84),(R Z4936 u63 63),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1854,(R Z6008 u52 52),Z1854,Z1854⟩,⟨Z2681,(R Z6902 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z391,Z4207,Z391,Z391⟩,⟨(R u56 Z1211 56),Z5109,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2028 103),Z6276,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z7173 u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z559,(R (R Z4533 u32 32) u48 48),Z559,Z559⟩,⟨Z1410,(R Z5276 u63 63),Z1410,Z1410⟩,⟨(R u108 Z2269 108),Z6494,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3413,Z7323,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7364 u52 52),(R u1 Z18 1)⟩,⟨(R u108 Z595 108),(R Z4671 u63 63),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u84 Z1453 84),(R Z5455 u32 32),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2301 45),Z6564,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z163,Z3719,(R Z7495 u52 52),Z163⟩,⟨(R u84 Z923 84),Z4840,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5701 u48 48) u63 63),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6787 u52 52) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4062,(R Z7735 u52 52),(R Z323 u39 39)⟩,⟨Z1122,Z4992,Z1122,Z1122⟩,⟨Z1936,Z6082,Z1936,Z1936⟩,⟨(R (R Z2784 u120 120) u126 126),Z6954,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z466,Z4336,Z466,Z466⟩,⟨(R u93 Z1293 93),Z5151,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z6352,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7202,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z7403 u80 80),Z35⟩,⟨Z682,Z4751,Z682,Z682⟩,⟨(R u93 Z1489 93),(R Z5521 u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z6654 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3848,Z7522,(R u84 Z187 84)⟩,⟨(R u84 Z971 84),Z4869,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,(R Z5756 u48 48),Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6831,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z356,(R Z4119 u63 63),(R Z7782 u52 52),Z356⟩,⟨Z1147,Z5022,Z1147,Z1147⟩,⟨Z1967,Z6170,Z1967,Z1967⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7060,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z501,(R Z4426 u32 32),Z501,Z501⟩,⟨Z1347,(R Z5217 u48 48),Z1347,Z1347⟩,⟨(R u108 Z2173 108),Z6410,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3318,(R Z7251 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R Z7432 u80 80),(R u65 Z67 65)⟩,⟨Z747,Z4774,Z747,Z747⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5588,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2362 109),Z6719,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z263,Z3879,Z7559,Z263⟩,⟨(R u84 Z1029 84),Z4914,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1831,(R Z5970 u80 80),Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6860,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z4156,Z372,Z372⟩,⟨Z1180,Z5088,Z1180,Z1180⟩,⟨(R u103 Z2012 103),(R Z6236 u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 Z2965 62),Z7099,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z533,(R Z4510 u63 63),Z533,Z533⟩,⟨Z1380,(R Z5253 u48 48),Z1380,Z1380⟩,⟨(R u108 Z2218 108),Z6458,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3357,(R (R Z7301 u52 52) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R (R Z7462 u52 52) u80 80),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4813,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5653 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6766,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z290,(R Z4008 u32 32),(R Z7674 u52 52),Z290⟩,⟨(R u29 Z1057 29),Z4960,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1858 108),Z6018,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2714 113),Z6918,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4213,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1229,Z5117,Z1229,Z1229⟩,⟨Z2043,(R Z6302 u80 80),Z2043,Z2043⟩,⟨(R u124 Z3031 124),Z7178,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z563,(R (R Z4550 u32 32) u63 63),Z563,Z563⟩,⟨Z1416,(R Z5298 u48 48),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6502,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3430,Z7333,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7373,(R u65 Z22 65)⟩,⟨(R u108 Z606 108),Z4734,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5466,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2310 45),(R Z6580 u52 52),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3756,Z7502,(R Z167 u20 20)⟩,⟨Z927,(R Z4848 u63 63),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5712 u32 32) u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4070,(R Z7742 u52 52),(R u103 Z335 103)⟩,⟨Z1133,(R Z5001 u63 63),Z1133,Z1133⟩,⟨Z1945,Z6114,Z1945,Z1945⟩,⟨(R u56 Z2791 56),Z6977,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z475,(R Z4352 u48 48),Z475,Z475⟩,⟨Z1309,Z5159,Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7207,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R Z7409 u80 80),(R u1 Z39 1)⟩,⟨Z696,(R Z4757 u32 32),Z696,Z696⟩,⟨(R u93 Z1493 93),(R Z5532 u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R Z6662 u52 52),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3855,Z7531,(R u1 Z206 1)⟩,⟨(R u84 Z1016 84),(R Z4888 u63 63),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1774,(R Z5774 u48 48),Z1774,Z1774⟩,⟨(R u113 Z2558 113),Z6837,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z360,Z4130,(R Z7804 u52 52),Z360⟩,⟨Z1155,(R Z5042 u48 48),Z1155,Z1155⟩,⟨Z1972,Z6182,Z1972,Z1972⟩,⟨Z2893,(R Z7071 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z507,Z4443,Z507,Z507⟩,⟨Z1355,Z5228,Z1355,Z1355⟩,⟨(R u108 Z2178 108),Z6418,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3323,(R Z7266 u52 52),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R Z7438 u52 52) u80 80),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),(R Z4779 u48 48),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5603 u32 32) u48 48),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6743,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z270,Z3979,(R Z7621 u52 52),Z270⟩,⟨(R u84 Z1033 84),Z4924,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u108 Z1846 108),Z5980,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2615 113),(R Z6872 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z378,Z4168,Z378,Z378⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨(R u103 Z2019 103),Z6248,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2988 124),Z7116,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z544,(R Z4518 u32 32),Z544,Z544⟩,⟨Z1393,(R Z5261 u32 32),Z1393,Z1393⟩,⟨(R u108 Z2223 108),(R Z6472 u52 52),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3378,Z7308,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R (R Z7474 u52 52) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4819,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z6771,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z294,Z4016,Z7689,Z294⟩,⟨Z1091,Z4969,Z1091,Z1091⟩,⟨(R u108 Z1862 108),Z6034,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2734,(R Z6932 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z404 u80 80),Z4227,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1235,(R Z5127 u32 32),Z1235,Z1235⟩,⟨(R u103 Z2057 103),(R Z6312 u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3037,Z7183,Z3037,Z3037⟩⟩,⟨⟨Z567,Z4556,Z567,Z567⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),Z5422,(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6520,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3454,Z7338,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z7385 u52 52),(R u65 Z26 65)⟩,⟨Z618,Z4739,Z618,Z618⟩,⟨(R u29 Z1474 29),(R Z5476 u48 48),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6594,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3773,Z7508,(R u84 Z177 84)⟩,⟨Z954,(R Z4853 u32 32),Z954,Z954⟩,⟨Z1734,(R (R Z5724 u32 32) u63 63),Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6809,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z4082,(R Z7754 u52 52),Z343⟩,⟨Z1137,(R Z5006 u32 32),Z1137,Z1137⟩,⟨Z1950,Z6134,Z1950,Z1950⟩,⟨(R u103 Z2833 103),Z7004,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z483,Z4381,Z483,Z483⟩,⟨Z1318,(R Z5182 u63 63),Z1318,Z1318⟩,⟨Z2156,Z6372,Z2156,Z2156⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7239,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R Z7415 u80 80),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),Z4762,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5546 u48 48),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6674,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7541,(R u65 Z233 65)⟩,⟨(R u84 Z1021 84),Z4904,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u103 Z1796 103),(R (R Z5810 u48 48) u63 63),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2587 49),Z6845,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z364,Z4138,(R Z7834 u52 52),Z364⟩,⟨Z1165,Z5059,Z1165,Z1165⟩,⟨Z1976,Z6194,Z1976,Z1976⟩,⟨(R u113 Z2927 113),Z7082,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z511,(R Z4472 u32 32),Z511,Z511⟩,⟨Z1359,(R Z5236 u32 32),Z1359,Z1359⟩,⟨Z2187,Z6430,Z2187,Z2187⟩,⟨Z3333,(R Z7281 u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7445 u80 80),(R u1 Z91 1)⟩,⟨Z778,Z4801,Z778,Z778⟩,⟨(R Z1552 u126 126),Z5611,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),Z6753,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3992,(R Z7646 u52 52),Z281⟩,⟨(R u84 Z1037 84),Z4928,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1850,Z5990,Z1850,Z1850⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6878,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z383,Z4194,Z383,Z383⟩,⟨Z1200,(R Z5097 u48 48),Z1200,Z1200⟩,⟨(R u103 Z2024 103),Z6264,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7150,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z551,(R Z4528 u32 32),Z551,Z551⟩,⟨Z1406,Z5268,Z1406,Z1406⟩,⟨Z2231,Z6482,Z2231,Z2231⟩,⟨Z3392,Z7312,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R Z7481 u80 80),(R u65 Z129 65)⟩,⟨Z901,Z4826,Z901,Z901⟩,⟨(R Z1653 u80 80),Z5666,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z6777,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,(R Z4032 u48 48),(R Z7699 u52 52),Z298⟩,⟨Z1108,Z4979,Z1108,Z1108⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6941 u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1244 84),(R Z5138 u32 32),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2063 103),(R (R Z6326 u52 52) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3051,(R Z7191 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z573,Z4567,Z573,Z573⟩,⟨(R u84 Z1444 84),Z5433,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6546 u52 52),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3460,(R Z7347 u52 52),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R Z7356 u52 52),(R u1 Z5 1)⟩,⟨(R Z588 u44 44),(R Z4619 u63 63),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u84 Z1450 84),Z5444,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2290 108),Z6558,(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z150,Z3715,Z7491,Z150⟩,⟨(R u84 Z920 84),(R Z4833 u48 48),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5692 u63 63),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),(R Z6783 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z317,Z4051,(R Z7721 u52 52),Z317⟩,⟨Z1118,(R Z4986 u48 48),Z1118,Z1118⟩,⟨Z1925,Z6070,Z1925,Z1925⟩,⟨(R (R Z2781 u120 120) u126 126),Z6950,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z459,Z4330,Z459,Z459⟩,⟨(R u93 Z1286 93),(R (R Z5147 u32 32) u63 63),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R Z6342 u80 80),Z2083,Z2083⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7197 u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7400 u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4745,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5510 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6614,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3840,(R Z7516 u52 52),(R u84 Z183 84)⟩,⟨(R u84 Z967 84),Z4862,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1757,(R (R Z5742 u32 32) u63 63),Z1757,Z1757⟩,⟨(R u113 Z2551 113),Z6826,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z4095,Z7771,Z353⟩,⟨Z1144,Z5015,Z1144,Z1144⟩,⟨Z1962,Z6154,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7053 u80 80),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z497,(R Z4402 u48 48),Z497,Z497⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨(R u108 Z2166 108),Z6402,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3261 u128 128),Z7246,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R Z7426 u80 80),(R u65 Z64 65)⟩,⟨Z732,Z4771,Z732,Z732⟩,⟨(R u29 Z1506 29),(R Z5576 u63 63),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6690,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z258,Z3876,(R Z7553 u52 52),Z258⟩,⟨(R u84 Z1026 84),(R Z4910 u32 32),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1819,Z5962,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6854,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z4151,Z369,Z369⟩,⟨Z1171,Z5066,Z1171,Z1171⟩,⟨(R u103 Z2009 103),Z6214,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,(R Z7089 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z524,Z4492,Z524,Z524⟩,⟨Z1369,Z5248,Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z6452,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R Z7296 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,(R (R Z7455 u52 52) u80 80),(R u1 Z102 1)⟩,⟨(R Z799 u48 48),Z4807,(R Z799 u48 48),(R Z799 u48 48)⟩,⟨(R u93 Z1580 93),Z5632,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 Z2466 108),Z6759,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z287,Z4003,Z7662,Z287⟩,⟨Z1042,(R Z4955 u32 32),Z1042,Z1042⟩,⟨(R u108 Z1855 108),Z6010,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),Z6907,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z392,(R Z4210 u32 32),Z392,Z392⟩,⟨(R u56 Z1217 56),(R Z5110 u48 48),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2029 103),Z6278,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3026 124),Z7174,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z560,(R (R Z4534 u32 32) u48 48),Z560,Z560⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6496,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3417,Z7324,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7365,(R u65 Z19 65)⟩,⟨(R u108 Z600 108),(R Z4691 u63 63),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5458 u32 32),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2302 45),Z6570,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3733,Z7498,(R Z164 u20 20)⟩,⟨(R u84 Z924 84),Z4842,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5708 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6788 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4064,Z7736,(R Z325 u39 39)⟩,⟨Z1124,Z4993,Z1124,Z1124⟩,⟨Z1937,Z6086,Z1937,Z1937⟩,⟨(R Z2785 u126 126),Z6959,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z469,(R Z4349 u48 48),Z469,Z469⟩,⟨(R u93 Z1299 93),(R Z5152 u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),Z6354,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7203,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R (R Z7405 u52 52) u80 80),(R u1 Z36 1)⟩,⟨Z693,Z4753,Z693,Z693⟩,⟨(R u93 Z1490 93),Z5522,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z6656 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z189,Z3849,Z7523,Z189⟩,⟨(R u84 Z972 84),Z4870,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1762,(R Z5760 u63 63),Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z6833 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,(R Z4120 u63 63),(R Z7785 u52 52),Z357⟩,⟨Z1148,Z5023,Z1148,Z1148⟩,⟨Z1968,(R Z6174 u80 80),Z1968,Z1968⟩,⟨(R u56 Z2856 56),(R Z7068 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z502,(R Z4427 u32 32),Z502,Z502⟩,⟨Z1348,(R Z5221 u63 63),Z1348,Z1348⟩,⟨(R u108 Z2175 108),Z6412,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3319,Z7252,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R Z7434 u80 80),(R u65 Z68 65)⟩,⟨Z748,Z4775,Z748,Z748⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5593 u48 48),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2364 109),Z6721,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3881,Z7570,Z267⟩,⟨(R u84 Z1030 84),Z4915,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1840 u44 44),(R Z5972 u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2612 113),Z6861,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z373,Z4163,Z373,Z373⟩,⟨Z1184,Z5089,Z1184,Z1184⟩,⟨(R u103 Z2013 103),Z6238,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2970 u60 60),Z7102,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z536,(R Z4511 u63 63),Z536,Z536⟩,⟨Z1383,(R Z5257 u63 63),Z1383,Z1383⟩,⟨(R u108 Z2219 108),Z6460,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,(R Z7302 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R Z7463 u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4814,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5654 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6768,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z291,Z4011,(R Z7676 u52 52),Z291⟩,⟨(R u93 Z1070 93),(R Z4961 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1859 108),Z6022,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2719 113),Z6922,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4215,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1230,Z5118,Z1230,Z1230⟩,⟨(R u56 Z2046 56),(R Z6305 u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3032 124),Z7179,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z564,(R (R Z4551 u32 32) u63 63),Z564,Z564⟩,⟨(R (R Z1434 u20 20) u32 32),(R Z5302 u63 63),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u108 Z2275 108),(R Z6510 u52 52),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3434,Z7334,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7375,(R u65 Z23 65)⟩,⟨(R u108 Z607 108),Z4736,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u124 Z1458 124),(R Z5468 u48 48),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6582,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R u84 Z173 84),Z3763,Z7503,(R u84 Z173 84)⟩,⟨Z934,(R Z4849 u32 32),Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5716 u32 32) u63 63),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6801,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z336 103),(R Z4078 u32 32),Z7743,(R u103 Z336 103)⟩,⟨Z1134,(R Z5002 u32 32),Z1134,Z1134⟩,⟨Z1946,Z6118,Z1946,Z1946⟩,⟨(R u103 Z2827 103),(R Z6986 u52 52),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z476,(R Z4366 u63 63),Z476,Z476⟩,⟨Z1310,Z5172,Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z6366,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7209 u52 52),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R Z7411 u80 80),(R u1 Z40 1)⟩,⟨Z715,Z4758,Z715,Z715⟩,⟨(R u93 Z1494 93),(R Z5536 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R Z6664 u52 52),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3856,(R Z7533 u52 52),(R u65 Z221 65)⟩,⟨(R u84 Z1017 84),(R Z4889 u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1788 u39 39),(R Z5778 u63 63),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z6839,Z2574,Z2574⟩⟩,⟨⟨Z361,Z4132,(R Z7806 u52 52),Z361⟩,⟨Z1158,(R Z5046 u63 63),Z1158,Z1158⟩,⟨Z1973,Z6185,Z1973,Z1973⟩,⟨(R u49 Z2895 49),(R (R Z7076 u52 52) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z508,Z4447,Z508,Z508⟩,⟨Z1356,Z5229,Z1356,Z1356⟩,⟨Z2179,Z6420,Z2179,Z2179⟩,⟨Z3325,Z7267,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7439 u80 80),Z88⟩,⟨(R Z773 u80 80),(R Z4783 u63 63),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5607 u32 32) u63 63),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6748,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z275,Z3982,Z7625,Z275⟩,⟨(R u84 Z1034 84),Z4925,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1847,Z5982,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6874,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z379,(R Z4169 u48 48),Z379,Z379⟩,⟨Z1195,Z5093,Z1195,Z1195⟩,⟨(R u103 Z2021 103),Z6254,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2997 u126 126),Z7120,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z545,(R Z4520 u32 32),Z545,Z545⟩,⟨Z1394,(R Z5262 u32 32),Z1394,Z1394⟩,⟨(R u108 Z2224 108),Z6473,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3674,(R (R Z7475 u52 52) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4820,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5662 u32 32) u63 63),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),(R Z6773 u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z4022,(R Z7691 u52 52),Z295⟩,⟨Z1095,Z4973,Z1095,Z1095⟩,⟨Z1863,Z6038,Z1863,Z1863⟩,⟨Z2744,(R Z6934 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R Z405 u80 80),(R Z4234 u48 48),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1238 84),Z5128,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2058 103),(R Z6314 u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3038,Z7185,Z3038,Z3038⟩⟩,⟨⟨Z568,Z4562,Z568,Z568⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R Z5426 u48 48),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R u108 Z2279 108),Z6534,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3455,Z7343,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R Z7386 u52 52),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4740 u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5480 u63 63),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6596,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z178,Z3774,Z7510,Z178⟩,⟨(R Z957 u20 20),(R (R Z4854 u32 32) u48 48),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1735,(R Z5732 u32 32),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6813,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4084,(R Z7757 u52 52),(R u103 Z344 103)⟩,⟨Z1138,(R (R Z5007 u32 32) u48 48),Z1138,Z1138⟩,⟨Z1951,Z6138,Z1951,Z1951⟩,⟨(R Z2835 u120 120),Z7011,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z486,Z4382,Z486,Z486⟩,⟨Z1321,(R (R Z5186 u48 48) u63 63),Z1321,Z1321⟩,⟨(R Z2157 u44 44),(R Z6378 u52 52),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3255,Z7240,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z7421 u80 80),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),(R Z4763 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5550 u63 63),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6678,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z244,Z3868,Z7542,Z244⟩,⟨(R u84 Z1022 84),Z4906,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z1808 103),(R (R Z5846 u48 48) u63 63),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z6846,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z4139,(R Z7835 u52 52),Z365⟩,⟨Z1166,Z5060,Z1166,Z1166⟩,⟨(R u103 Z2004 103),Z6198,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2933 113),Z7084,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4474,Z512,Z512⟩,⟨Z1360,Z5237,Z1360,Z1360⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,⟨Z3335,Z7285,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R (R Z7447 u52 52) u80 80),(R u1 Z92 1)⟩,⟨Z779,(R Z4802 u32 32),Z779,Z779⟩,⟨Z1553,(R Z5612 u48 48),Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6754,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3994,(R Z7654 u52 52),Z282⟩,⟨(R u84 Z1038 84),Z4930,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1851,Z5994,Z1851,Z1851⟩,⟨(R u124 Z2668 124),Z6887,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z385,Z4196,Z385,Z385⟩,⟨Z1201,(R Z5101 u63 63),Z1201,Z1201⟩,⟨(R u103 Z2025 103),(R Z6270 u52 52),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z7158 u52 52),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z555,(R Z4530 u32 32),Z555,Z555⟩,⟨Z1407,Z5270,Z1407,Z1407⟩,⟨Z2233,Z6484,Z2233,Z2233⟩,⟨Z3393,(R Z7314 u52 52),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R Z7484 u80 80),(R u65 Z130 65)⟩,⟨(R Z904 u20 20),Z4828,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5667 u48 48),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2509 113),(R Z6779 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z299,(R Z4046 u63 63),Z7700,Z299⟩,⟨Z1111,(R Z4980 u32 32),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6054,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2750 56),(R Z6944 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4316,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1251 u120 120),(R Z5139 u32 32),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2065 103),(R (R Z6328 u52 52) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3080 124),(R Z7192 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z576,(R Z4587 u63 63),Z576,Z576⟩,⟨Z1445,Z5434,Z1445,Z1445⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6548 u52 52),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3462,Z7348,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,Z7357,(R u1 Z8 1)⟩,⟨Z593,Z4651,Z593,Z593⟩,⟨Z1451,(R Z5449 u48 48),Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6560,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z159,Z3716,Z7492,Z159⟩,⟨(R u84 Z921 84),(R Z4837 u63 63),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5693 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6784 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z321,Z4052,Z7725,Z321⟩,⟨Z1119,(R Z4990 u63 63),Z1119,Z1119⟩,⟨Z1928,(R Z6078 u52 52),Z1928,Z1928⟩,⟨(R (R Z2782 u120 120) u126 126),Z6951,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z462,Z4332,Z462,Z462⟩,⟨(R u93 Z1287 93),Z5148,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z6344 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7199 u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,(R Z7401 u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4746 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5516 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6618,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3841,Z7517,(R u84 Z184 84)⟩,⟨(R u84 Z968 84),(R Z4863 u48 48),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1759,(R (R (R Z5746 u32 32) u48 48) u63 63),Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6829,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,(R Z4117 u63 63),Z7773,Z354⟩,⟨Z1145,(R Z5016 u48 48),Z1145,Z1145⟩,⟨Z1963,Z6156,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7054,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z498,(R Z4404 u48 48),Z498,Z498⟩,⟨Z1332,Z5215,Z1332,Z1332⟩,⟨Z2170,Z6404,Z2170,Z2170⟩,⟨Z3263,Z7248,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R (R Z7428 u52 52) u80 80),(R u65 Z65 65)⟩,⟨Z745,Z4772,Z745,Z745⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5580 u48 48) u63 63),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2359 109),Z6694,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z261,Z3877,(R Z7554 u52 52),Z261⟩,⟨(R u84 Z1027 84),Z4911,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1822,Z5966,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z6857 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z370,Z4152,Z370,Z370⟩,⟨Z1172,Z5067,Z1172,Z1172⟩,⟨(R u103 Z2010 103),Z6218,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2953 62),Z7093,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z528,(R Z4494 u48 48),Z528,Z528⟩,⟨Z1370,Z5249,Z1370,Z1370⟩,⟨(R Z2213 u44 44),Z6454,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R Z7297 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R Z7456 u80 80),(R u1 Z103 1)⟩,⟨(R (R Z802 u32 32) u48 48),(R Z4808 u48 48),(R (R Z802 u32 32) u48 48),(R (R Z802 u32 32) u48 48)⟩,⟨(R u93 Z1581 93),(R Z5637 u63 63),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2472 108),Z6761,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z288,(R Z4006 u32 32),Z7665,Z288⟩,⟨(R u29 Z1044 29),Z4956,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6909,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z395,(R Z4211 u32 32),Z395,Z395⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z5114 u63 63),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2030,(R Z6294 u80 80),Z2030,Z2030⟩,⟨(R u124 Z3029 124),Z7176,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z561,(R (R Z4535 u32 32) u48 48),Z561,Z561⟩,⟨Z1412,(R Z5293 u48 48),Z1412,Z1412⟩,⟨(R u108 Z2272 108),Z6498,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3422,(R Z7326 u52 52),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7371 u52 52),(R u65 Z20 65)⟩,⟨(R u108 Z601 108),(R (R Z4707 u48 48) u63 63),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u124 Z1455 124),(R (R Z5459 u32 32) u48 48),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2303 45),Z6572,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3735,Z7499,(R Z165 u20 20)⟩,⟨(R u84 Z925 84),Z4843,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5710 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6790 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4066,Z7738,(R u103 Z330 103)⟩,⟨Z1127,Z4996,Z1127,Z1127⟩,⟨Z1940,Z6090,Z1940,Z1940⟩,⟨(R (R Z2786 u120 120) u126 126),Z6966,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z471,(R Z4350 u48 48),Z471,Z471⟩,⟨Z1304,(R Z5156 u63 63),Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6356,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7205,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z7406 u80 80),(R u1 Z37 1)⟩,⟨Z694,Z4754,Z694,Z694⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R Z6658 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z194,Z3852,(R Z7525 u52 52),Z194⟩,⟨Z980,(R Z4875 u63 63),Z980,Z980⟩,⟨Z1763,Z5768,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6834,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z358,Z4123,Z7789,Z358⟩,⟨Z1151,(R Z5028 u63 63),Z1151,Z1151⟩,⟨Z1969,(R Z6176 u80 80),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7069 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z504,Z4430,Z504,Z504⟩,⟨Z1353,Z5222,Z1353,Z1353⟩,⟨(R u108 Z2176 108),Z6414,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3320,Z7257,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R Z7435 u80 80),(R u65 Z69 65)⟩,⟨Z750,Z4777,Z750,Z750⟩,⟨(R u93 Z1527 93),(R Z5601 u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6723,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z268,Z3974,Z7573,Z268⟩,⟨(R u84 Z1031 84),(R Z4916 u48 48),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5974,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u113 Z2613 113),(R Z6869 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z374,Z4164,Z374,Z374⟩,⟨Z1190,Z5090,Z1190,Z1190⟩,⟨(R u103 Z2015 103),Z6242,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z2976 124),Z7107,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z537,(R Z4512 u63 63),Z537,Z537⟩,⟨Z1386,(R Z5258 u32 32),Z1386,Z1386⟩,⟨(R u108 Z2220 108),Z6462,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,(R Z7305 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R Z7464 u80 80),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4815 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5656 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6769,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z292,Z4012,Z7680,Z292⟩,⟨(R u93 Z1076 93),(R Z4965 u63 63),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z6024,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6923,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z402,Z4219,Z402,Z402⟩,⟨(R u84 Z1232 84),Z5121,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 Z2049 56),(R Z6306 u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3034 124),Z7180,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z565,Z4553,Z565,Z565⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R Z5306 u48 48) u63 63),(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6512 u52 52),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3451,Z7335,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7383 u52 52),(R u65 Z24 65)⟩,⟨(R u108 Z611 108),Z4737,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5472 u63 63),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2313 109),Z6586,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3765,Z7504,(R u84 Z175 84)⟩,⟨Z936,(R Z4850 u32 32),Z936,Z936⟩,⟨Z1712,(R Z5719 u32 32),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6806,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,(R Z4079 u32 32),Z7745,Z340⟩,⟨Z1135,(R Z5003 u32 32),Z1135,Z1135⟩,⟨Z1947,Z6122,Z1947,Z1947⟩,⟨Z2828,Z6987,Z2828,Z2828⟩⟩,⟨⟨Z478,(R Z4378 u32 32),Z478,Z478⟩,⟨Z1315,(R Z5177 u63 63),Z1315,Z1315⟩,⟨Z2133,Z6368,Z2133,Z2133⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z7232 u52 52),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R Z7412 u80 80),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),Z4759,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5537 u32 32) u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z6666 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,Z7534,(R u65 Z227 65)⟩,⟨(R u84 Z1018 84),(R Z4893 u63 63),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,(R (R Z5782 u48 48) u63 63),Z1789,Z1789⟩,⟨Z2575,(R Z6842 u52 52),Z2575,Z2575⟩⟩,⟨⟨Z362,Z4134,Z7810,Z362⟩,⟨Z1160,(R (R Z5050 u48 48) u63 63),Z1160,Z1160⟩,⟨Z1974,Z6186,Z1974,Z1974⟩,⟨(R Z2916 u61 61),(R Z7077 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z509,(R Z4467 u63 63),Z509,Z509⟩,⟨Z1357,(R Z5230 u48 48),Z1357,Z1357⟩,⟨Z2180,(R Z6426 u52 52),Z2180,Z2180⟩,⟨Z3326,Z7269,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z7441 u80 80),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4799,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5608,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R Z6749 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z276,Z3990,Z7635,Z276⟩,⟨(R u84 Z1035 84),(R Z4926 u32 32),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1848,Z5986,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z6875,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,(R Z4171 u48 48),Z380,Z380⟩,⟨Z1196,Z5095,Z1196,Z1196⟩,⟨(R u103 Z2022 103),Z6256,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2999,Z7123,Z2999,Z2999⟩⟩,⟨⟨Z548,(R Z4526 u32 32),Z548,Z548⟩,⟨Z1396,(R (R Z5263 u32 32) u48 48),Z1396,Z1396⟩,⟨(R u108 Z2225 108),Z6474,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3385,Z7310,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R (R Z7476 u52 52) u80 80),(R u65 Z127 65)⟩,⟨Z883,(R Z4821 u48 48),Z883,Z883⟩,⟨(R u93 Z1595 93),Z5663,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z6774,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z4026,Z7692,Z296⟩,⟨Z1102,(R Z4974 u48 48),Z1102,Z1102⟩,⟨(R u108 Z1864 108),(R Z6042 u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6936 u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z406,(R Z4250 u63 63),Z406,Z406⟩,⟨(R u84 Z1239 84),Z5132,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2060 103),(R Z6316 u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3043,(R Z7188 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z570,Z4563,Z570,Z570⟩,⟨Z1440,(R Z5430 u63 63),Z1440,Z1440⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6538,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3456,Z7344,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,Z7390,(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4741,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5489 u48 48),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),(R Z6606 u52 52),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3823,Z7512,(R u84 Z179 84)⟩,⟨(R Z958 u20 20),(R (R Z4858 u32 32) u63 63),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,(R (R Z5733 u32 32) u48 48),Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6821,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4086,Z7760,(R u103 Z345 103)⟩,⟨Z1140,(R (R Z5011 u32 32) u63 63),Z1140,Z1140⟩,⟨Z1954,(R Z6146 u52 52),Z1954,Z1954⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7025 u52 52),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z488,Z4383,Z488,Z488⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨(R Z2158 u44 44),(R Z6380 u52 52),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3258 u128 128),(R Z7242 u52 52),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3581,(R Z7423 u80 80),(R u1 Z45 1)⟩,⟨Z722,(R Z4767 u63 63),Z722,Z722⟩,⟨(R u93 Z1499 93),Z5553,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6681,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3873,Z7543,Z247⟩,⟨(R u84 Z1023 84),Z4907,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1809 103),(R (R Z5856 u48 48) u63 63),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R Z6850 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,(R Z4146 u32 32),(R Z7840 u52 52),Z366⟩,⟨Z1167,(R Z5062 u32 32),Z1167,Z1167⟩,⟨(R u103 Z2006 103),Z6202,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2934 113),Z7085,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z518,Z4476,Z518,Z518⟩,⟨Z1362,Z5240,Z1362,Z1362⟩,⟨Z2209,Z6438,Z2209,Z2209⟩,⟨Z3337,(R Z7293 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R Z7448 u80 80),(R u1 Z99 1)⟩,⟨Z782,Z4803,Z782,Z782⟩,⟨(R u29 Z1564 29),(R Z5616 u63 63),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6755,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z284,Z3996,Z7655,Z284⟩,⟨(R u84 Z1039 84),Z4931,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u108 Z1852 108),Z5998,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6896,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z386,Z4198,Z386,Z386⟩,⟨Z1204,Z5102,Z1204,Z1204⟩,⟨(R u103 Z2026 103),(R Z6272 u52 52),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z7161 u52 52),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z556,(R Z4531 u32 32),Z556,Z556⟩,⟨Z1408,Z5271,Z1408,Z1408⟩,⟨Z2235,Z6486,Z2235,Z2235⟩,⟨Z3395,Z7315,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R Z7486 u80 80),Z139⟩,⟨(R Z906 u20 20),Z4829,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5671 u63 63),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2510 113),(R Z6780 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,(R Z4047 u63 63),(R Z7706 u52 52),Z300⟩,⟨Z1112,Z4981,Z1112,Z1112⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6058,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2754 62),Z6947,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,(R Z5141 u32 32),Z1254,Z1254⟩,⟨Z2069,(R Z6330 u80 80),Z2069,Z2069⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7193 u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z577,(R Z4588 u63 63),Z577,Z577⟩,⟨(R u124 Z1446 124),Z5436,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2286 108),Z6550,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3463,Z7349,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z7362,(R u1 Z15 1)⟩,⟨Z594,(R Z4670 u63 63),Z594,Z594⟩,⟨(R u124 Z1452 124),(R Z5454 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z6562,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3718,Z7493,(R Z162 u20 20)⟩,⟨(R u84 Z922 84),Z4839,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5697 u63 63),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6785 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4055,Z7733,(R Z322 u39 39)⟩,⟨Z1121,(R Z4991 u32 32),Z1121,Z1121⟩,⟨Z1934,(R Z6080 u52 52),Z1934,Z1934⟩,⟨(R Z2783 u120 120),(R Z6953 u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z465,Z4334,Z465,Z465⟩,⟨(R u93 Z1292 93),Z5150,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2095 45),Z6350,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3093 124),(R Z7200 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7402 u80 80),(R u65 Z34 65)⟩,⟨Z671,(R Z4750 u63 63),Z671,Z671⟩,⟨(R u93 Z1488 93),(R Z5520 u63 63),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6622,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3842,Z7520,(R u84 Z186 84)⟩,⟨(R u84 Z970 84),(R Z4867 u63 63),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1760,Z5754,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z6830,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z355,(R Z4118 u63 63),Z7774,Z355⟩,⟨Z1146,(R Z5020 u63 63),Z1146,Z1146⟩,⟨Z1966,Z6158,Z1966,Z1966⟩,⟨(R u56 Z2850 56),Z7056,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z499,(R Z4418 u63 63),Z499,Z499⟩,⟨Z1336,Z5216,Z1336,Z1336⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨Z3317,Z7249,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R Z7429 u80 80),(R u65 Z66 65)⟩,⟨Z746,(R Z4773 u32 32),Z746,Z746⟩,⟨(R u29 Z1508 29),(R Z5587 u32 32),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R Z6716 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z262,Z3878,(R Z7555 u52 52),Z262⟩,⟨(R u84 Z1028 84),Z4912,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6858,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z371,Z4155,Z371,Z371⟩,⟨Z1173,(R Z5068 u48 48),Z1173,Z1173⟩,⟨(R u103 Z2011 103),(R Z6234 u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 Z2964 62),Z7095,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z531,(R Z4496 u48 48),Z531,Z531⟩,⟨Z1374,Z5251,Z1374,Z1374⟩,⟨(R u108 Z2217 108),Z6456,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3355,(R Z7298 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7459 u80 80),(R u1 Z104 1)⟩,⟨(R (R Z803 u32 32) u48 48),(R Z4812 u63 63),(R (R Z803 u32 32) u48 48),(R (R Z803 u32 32) u48 48)⟩,⟨(R u93 Z1582 93),(R (R Z5646 u48 48) u63 63),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6764 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z289,(R Z4007 u32 32),(R Z7673 u52 52),Z289⟩,⟨(R u29 Z1056 29),Z4957,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,Z6014,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z6912,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z398,(R Z4212 u32 32),Z398,Z398⟩,⟨(R u84 Z1228 84),(R Z5116 u32 32),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 Z2042 56),(R Z6298 u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3030 124),Z7177,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z562,(R (R Z4536 u32 32) u48 48),Z562,Z562⟩,⟨Z1413,(R Z5297 u63 63),Z1413,Z1413⟩,⟨(R u108 Z2273 108),Z6500,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3427,Z7332,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7372,(R u65 Z21 65)⟩,⟨Z605,Z4733,Z605,Z605⟩,⟨(R u84 Z1456 84),Z5464,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2306 45),(R Z6578 u52 52),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3737,Z7501,(R Z166 u20 20)⟩,⟨Z926,(R Z4844 u48 48),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5711 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6791 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4067,Z7739,(R u103 Z333 103)⟩,⟨Z1132,(R Z4997 u48 48),Z1132,Z1132⟩,⟨Z1943,(R Z6110 u80 80),Z1943,Z1943⟩,⟨Z2787,Z6974,Z2787,Z2787⟩⟩,⟨⟨Z472,(R Z4351 u48 48),Z472,Z472⟩,⟨Z1307,Z5158,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7206,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R Z7408 u80 80),(R u1 Z38 1)⟩,⟨Z695,Z4755,Z695,Z695⟩,⟨(R u93 Z1492 93),(R Z5527 u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R Z6660 u52 52),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,Z7526,(R u1 Z195 1)⟩,⟨Z988,Z4883,Z988,Z988⟩,⟨Z1765,(R Z5773 u63 63),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6836,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z359,Z4124,(R Z7803 u52 52),Z359⟩,⟨Z1154,(R Z5041 u63 63),Z1154,Z1154⟩,⟨Z1971,Z6178,Z1971,Z1971⟩,⟨(R u56 (R Z2863 u52 52) 56),(R Z7070 u80 80),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨Z506,Z4442,Z506,Z506⟩,⟨Z1354,Z5225,Z1354,Z1354⟩,⟨(R u108 Z2177 108),Z6416,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3321,(R Z7259 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7436 u80 80),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),Z4778,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5602 u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6726,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z269,Z3978,(R Z7618 u52 52),Z269⟩,⟨(R u84 Z1032 84),(R Z4920 u63 63),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R Z6871 u52 52),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z377,Z4167,Z377,Z377⟩,⟨Z1192,(R Z5091 u32 32),Z1192,Z1192⟩,⟨(R u103 Z2016 103),Z6246,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2987 124),(R Z7112 u52 52),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z539,(R Z4516 u32 32),Z539,Z539⟩,⟨Z1390,(R Z5259 u32 32),Z1390,Z1390⟩,⟨(R u108 Z2222 108),(R Z6470 u52 52),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3375,Z7307,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R Z7466 u80 80),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4817,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5657 u32 32),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z6770,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z293,Z4015,Z7688,Z293⟩,⟨(R u93 Z1077 93),(R Z4968 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1861 108),Z6030,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2731,Z6924,Z2731,Z2731⟩⟩,⟨⟨(R Z403 u80 80),Z4220,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u84 Z1233 84),(R Z5122 u48 48),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z6310 u80 80),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u124 Z3035 124),(R Z7182 u52 52),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z566,Z4555,Z566,Z566⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5420 u32 32),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u108 Z2277 108),Z6514,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3452,(R Z7337 u52 52),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7384 u52 52),(R u65 Z25 65)⟩,⟨(R Z612 u80 80),Z4738,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z5475,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6590,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z3767,(R Z7506 u52 52),Z176⟩,⟨Z953,(R Z4852 u32 32),Z953,Z953⟩,⟨Z1723,(R (R Z5720 u32 32) u48 48),Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6807,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4080 u32 32),Z7746,(R u103 Z341 103)⟩,⟨Z1136,(R Z5005 u32 32),Z1136,Z1136⟩,⟨Z1948,Z6130,Z1948,Z1948⟩,⟨(R u103 Z2830 103),Z7001,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z480,(R Z4380 u32 32),Z480,Z480⟩,⟨Z1316,(R Z5178 u48 48),Z1316,Z1316⟩,⟨Z2136,Z6370,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7238,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z7414 u80 80),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z4761,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5541 u32 32) u63 63),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6668 u52 52),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7540 u52 52),(R u65 Z232 65)⟩,⟨(R u84 Z1019 84),(R (R Z4897 u48 48) u63 63),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1791 u39 39),(R Z5806 u63 63),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),Z6843,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z363,Z4136,(R Z7833 u52 52),Z363⟩,⟨Z1161,Z5058,Z1161,Z1161⟩,⟨Z1975,Z6188,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7080 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,(R Z4470 u32 32),Z510,Z510⟩,⟨Z1358,(R Z5234 u63 63),Z1358,Z1358⟩,⟨Z2182,(R Z6428 u52 52),Z2182,Z2182⟩,⟨Z3328,(R Z7278 u52 52),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R Z7442 u80 80),(R u1 Z90 1)⟩,⟨Z776,Z4800,Z776,Z776⟩,⟨(R u93 Z1534 93),Z5610,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6750,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z277,Z3991,Z7638,Z277⟩,⟨(R u84 Z1036 84),Z4927,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u108 Z1849 108),Z5988,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2626,Z6876,Z2626,Z2626⟩⟩,⟨⟨Z382,(R Z4187 u63 63),Z382,Z382⟩,⟨Z1198,Z5096,Z1198,Z1198⟩,⟨(R u103 Z2023 103),Z6262,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3015,(R Z7146 u52 52),Z3015,Z3015⟩⟩,⟨⟨Z550,(R Z4527 u32 32),Z550,Z550⟩,⟨Z1402,(R (R Z5267 u32 32) u63 63),Z1402,Z1402⟩,⟨Z2230,Z6478,Z2230,Z2230⟩,⟨Z3386,Z7311,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R (R Z7477 u52 52) u80 80),(R u65 Z128 65)⟩,⟨Z900,(R Z4825 u63 63),Z900,Z900⟩,⟨Z1643,Z5665,Z1643,Z1643⟩,⟨(R u113 Z2507 113),Z6776,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z297,(R Z4030 u48 48),Z7697,Z297⟩,⟨Z1107,(R Z4978 u63 63),Z1107,Z1107⟩,⟨Z1867,Z6046,Z1867,Z1867⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z6938 u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4251 u63 63),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1241,(R Z5133 u48 48),Z1241,Z1241⟩,⟨(R u103 Z2061 103),(R Z6318 u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3044,(R Z7190 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z571,Z4564,Z571,Z571⟩,⟨(R u124 Z1443 124),(R Z5432 u32 32),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2281 108),Z6540,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3458,Z7345,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,(R Z7398 u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4742,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5494 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R Z6608 u52 52),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z180,Z3829,Z7513,Z180⟩,⟨(R Z959 u20 20),Z4859,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,(R (R Z5737 u32 32) u63 63),Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6823 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4088,Z7761,(R u103 Z346 103)⟩,⟨Z1142,Z5012,Z1142,Z1142⟩,⟨Z1957,(R Z6148 u52 52),Z1957,Z1957⟩,⟨(R u56 Z2843 56),Z7029,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z491,Z4384,Z491,Z491⟩,⟨Z1323,(R Z5211 u32 32),Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z6382,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3259 u128 128),Z7243,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R Z7424 u80 80),(R u65 Z62 65)⟩,⟨Z724,Z4769,Z724,Z724⟩,⟨Z1500,(R Z5571 u63 63),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6682,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z250,Z3874,Z7544,Z250⟩,⟨(R u84 Z1024 84),Z4908,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6851,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z367,(R Z4147 u32 32),Z7844,Z367⟩,⟨Z1169,Z5063,Z1169,Z1169⟩,⟨(R u103 Z2007 103),(R Z6210 u52 52),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2939 113),Z7086,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z519,Z4479,Z519,Z519⟩,⟨Z1364,(R Z5242 u48 48),Z1364,Z1364⟩,⟨(R Z2210 u44 44),Z6442,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,(R Z7294 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R Z7451 u80 80),(R u1 Z100 1)⟩,⟨Z788,Z4804,Z788,Z788⟩,⟨(R u29 Z1565 29),Z5618,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6756,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z285,Z3998,Z7657,Z285⟩,⟨(R u84 Z1040 84),(R Z4932 u48 48),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u108 Z1853 108),(R Z6006 u52 52),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6901,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z389,Z4203,Z389,Z389⟩,⟨(R u56 Z1205 56),Z5108,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2027 103),Z6274,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z3023 u60 60),Z7165,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z557,(R Z4532 u32 32),Z557,Z557⟩,⟨Z1409,(R Z5272 u48 48),Z1409,Z1409⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,⟨Z3397,Z7317,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7489,Z141⟩,⟨(R Z907 u20 20),Z4831,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5674,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2511 113),(R Z6781 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,(R Z4048 u63 63),Z7707,Z308⟩,⟨Z1114,Z4982,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6062,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,Z6948,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),(R Z4326 u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),(R Z5142 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2071,(R Z6334 u80 80),Z2071,Z2071⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7194 u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z579,Z4596,Z579,Z579⟩,⟨(R u84 Z1447 84),(R Z5438 u48 48),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6552,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3464,Z7353,Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32245 ok32245)
