import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s15769 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963880282695057480) (lf 155653) (lf 155653)) (node (lf 12416524441) (lf 1108004263508508740) (lf 12416524441) (lf 12416524441)) (lf 8855486620552901755048) (lf 3252619)) (node (node (lf 1745043) (lf 1008905279020564532) (lf 1745043) (lf 1745043)) (lf 44535120453701) (lf 16443662517) (lf 878307492667850806)) (node (node (lf 1400995) (lf 7674584199774221926408) (lf 1400995) (lf 1400995)) (lf 12544308438262711230532) (lf 70927023611969) (lf 783709903146827800)) (node (node (lf 1369155862660497452) (lf 7969930278730879074340) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 2089183) (lf 3506487) (lf 7822203200455068467230))) (node (node (node (lf 4764917767) (lf 1008905279020367916) (lf 4764917767) (lf 4764917767)) (node (lf 4362592311) (lf 1153055653616320582) (lf 4362592311) (lf 4362592311)) (lf 16175194343) (lf 878288798956634136)) (node (node (lf 100615985504407) (lf 9371846809433940754486) (lf 100615985504407) (lf 100615985504407)) (lf 57730333810761) (lf 16577781943) (lf 1008916280780783688)) (node (node (lf 127005875298439) (lf 74771488866312) (lf 127005875298439) (lf 127005875298439)) (lf 1777753) (lf 17248952513) (lf 8855256894083166552088)) (node (node (lf 12148170899) (lf 9445705834526858215462) (lf 12148170899) (lf 12148170899)) (lf 942181) (lf 3227973) (lf 7379562407478526738462))) (node (node (node (lf 11342520455) (lf 7084369475098456277038) (lf 11342520455) (lf 11342520455)) (lf 17114325175) (lf 62129856716849) (lf 954870333990141982)) (node (node (lf 1677910025) (lf 1080969471202000960) (lf 1677910025) (lf 1677910025)) (lf 12249124504285601153092) (lf 16443580601) (lf 1144046259834699888)) (node (node (lf 8560118005452542083208) (lf 8560262102494514708488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311441666201) (lf 3244321) (lf 8265096191712208519192)) (node (node (lf 65424633258023) (lf 8560262124484747264048) (lf 65424633258023) (lf 65424633258023)) (lf 7047258181) (lf 3391829) (lf 1080950779504328734))) (node (node (node (lf 1171593) (lf 819754093328646196) (lf 1171593) (lf 1171593)) (lf 1597507) (lf 132506789224625) (lf 123158389915744)) (node (node (lf 1302559) (lf 1144030862041055308) (lf 1302559) (lf 1302559)) (lf 16174948553) (lf 2089087) (lf 900812294651969560)) (node (node (lf 25841409253391) (lf 8707655918795945803798) (lf 25841409253391) (lf 25841409253391)) (lf 14899888330) (lf 3506477) (lf 954855490583167006)) (node (node (lf 1405158271937331252) (lf 9445831945212029468728) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 6912794663) (lf 3514795) (lf 131952670539820)))) (node (node (node (node (lf 1335443) (lf 123156577386572) (lf 1335443) (lf 1335443)) (node (lf 516139) (lf 972891874627551302) (lf 516139) (lf 516139)) (lf 15906726059) (lf 3449251)) (node (node (lf 116560313385106) (lf 9371900851529957670964) (lf 116560313385106) (lf 116560313385106)) (lf 48933703852103) (lf 16443547829) (lf 1080963977066709046)) (node (node (lf 10773348927598900822020) (lf 7969741112153366380552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 65426915254343) (lf 17249067201) (lf 8855220865286147522584)) (node (node (lf 11879702697) (lf 9002947946860493013028) (lf 11879702697) (lf 11879702697)) (lf 8657838173) (lf 3277113) (lf 7084360459103108497438))) (node (node (node (lf 11208302727) (lf 105558217064492) (lf 11208302727) (lf 11208302727)) (node (lf 4228309039) (lf 9002983999846767853648) (lf 4228309039) (lf 4228309039)) (lf 16175194287) (lf 107212584878104)) (node (node (lf 118209782161559) (lf 8265105215404137693238) (lf 118209782161559) (lf 118209782161559)) (lf 128107668906121) (lf 16577896681) (lf 123158389325900)) (node (node (lf 128104447402149) (lf 1098953083654275080) (lf 128104447402149) (lf 128104447402149)) (lf 53332287348809) (lf 3449251) (lf 7822284261949826400280)) (node (node (lf 1482805) (lf 9445561724836340236336) (lf 1482805) (lf 1482805)) (lf 1892581) (lf 3162439) (lf 8265006123018195828766))) (node (node (node (lf 13490135177) (lf 7822284274044454305838) (lf 13490135177) (lf 13490135177)) (lf 9371810785588483047582) (lf 111225898279995991998988336) (lf 1144021518340046878)) (node (node (lf 48932092846103) (lf 8855392024062220468288) (lf 48932092846103) (lf 48932092846103)) (lf 16040845455) (lf 17248755897) (lf 6641539518842936737816)) (node (node (lf 3154485291) (lf 9076770936559321677832) (lf 3154485291) (lf 3154485291)) (lf 15101272217) (lf 3260709) (lf 8855401009271242670104)) (node (node (lf 135802102669479) (lf 936849882932084792) (lf 135802102669479) (lf 135802102669479)) (lf 7852564517) (lf 3539285) (lf 8855392005370522796062))) (node (node (node (lf 14026924169) (lf 7379562419573154644020) (lf 14026924169) (lf 14026924169)) (lf 1728707) (lf 9445818463007429755056) (lf 139651064332414)) (node (node (lf 122058542669974) (lf 1080987063388209228) (lf 122058542669974) (lf 122058542669974)) (lf 1974481) (lf 115457138711704186634616894) (lf 1144006674530418712)) (node (node (lf 131404458762415) (lf 9445705825730765193238) (lf 131404458762415) (lf 131404458762415)) (lf 6510338135) (lf 3178801) (lf 1144006674933071902)) (node (node (lf 12416639157) (lf 140746078863428) (lf 12416639157) (lf 12416639157)) (lf 16577847527) (lf 3309929) (lf 954858789789138990)))) (node (node (node (node (lf 4630585349) (lf 1080981569588297814) (lf 4630585349) (lf 4630585349)) (node (lf 1564851) (lf 1153035862406725702) (lf 1564851) (lf 1564851)) (lf 110016382146554406048989228) (lf 3359103)) (node (node (lf 47832447049751) (lf 9372026952319524274228) (lf 47832447049751) (lf 47832447049751)) (lf 48933166964745) (lf 13798700558169410289718) (lf 107215269232704)) (node (node (lf 1368103) (lf 7969786148149640167432) (lf 1368103) (lf 1368103)) (lf 65426780905495) (lf 141304358772929) (lf 8264952076524132401176)) (node (node (lf 16174686383) (lf 9076590809066900946982) (lf 16174686383) (lf 16174686383)) (lf 106390194929471084095537232) (lf 3350935) (lf 8855247890182446678046))) (node (node (node (lf 747680011046158471) (lf 1144019866924613676) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 8523341871) (lf 9445804941206451241048) (lf 8523341871) (lf 8523341871)) (lf 16040911023) (lf 1144021517937393688)) (node (node (lf 118209782145159) (lf 7822320312737077985344) (lf 118209782145159) (lf 118209782145159)) (lf 127557845983368) (lf 17249001689) (lf 1008922877850550356)) (node (node (lf 128104984289445) (lf 972852292208869384) (lf 128104984289445) (lf 128104984289445)) (lf 48933972287513) (lf 3211529) (lf 9371810764144247308312)) (node (node (lf 16443154611) (lf 1044931877553078320) (lf 16443154611) (lf 16443154611)) (lf 1990887) (lf 3342663) (lf 7822320294045380313118))) (node (node (node (lf 11745222791) (lf 8265042160611307880494) (lf 11745222791) (lf 11745222791)) (lf 8657575993) (lf 141303419363561) (lf 98967322124340)) (node (node (lf 48932092846089) (lf 9371909865326282195008) (lf 48932092846089) (lf 48932092846089)) (lf 130856783577230) (lf 1153056760913395896) (lf 711652309108768792)) (node (node (lf 90673421238059478307651620) (lf 936826793187901454) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 778315) (lf 3211559) (lf 9372026936926361485336)) (node (node (lf 9076653869361651925142) (lf 936849882932101176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16443613413) (lf 3211609) (lf 9371909846634584522782))) (node (node (node (lf 14027202697) (lf 8855301945472603127860) (lf 14027202697) (lf 14027202697)) (lf 56630687899719) (lf 16577880275) (lf 131954482479148)) (node (node (lf 6509813785) (lf 9371954912317672259668) (lf 6509813785) (lf 6509813785)) (lf 14430150867) (lf 1153061708850118878) (lf 83567984345112)) (node (node (lf 8781442908838841073806) (lf 9445561718239270469668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 8523603999) (lf 3375413) (lf 954849988058644510)) (node (node (lf 12416639145) (lf 1071971067906097220) (lf 12416639145) (lf 12416639145)) (lf 1621353597059760200) (lf 3162479) (lf 100066833039414)))) (node (node (node (node (lf 4764803079) (lf 1144046258022760560) (lf 4764803079) (lf 4764803079)) (node (lf 4362575925) (lf 1098997064119550022) (lf 4362575925) (lf 4362575925)) (lf 1957999) (lf 3473791)) (node (node (lf 87421443301523) (lf 8265006136212335362102) (lf 87421443301523) (lf 87421443301523)) (lf 44535120437257) (lf 17114783975) (lf 1080971125838446656)) (node (node (lf 96218610196615) (lf 828737102924939272) (lf 96218610196615) (lf 96218610196615)) (lf 9076798002144061571222) (lf 17248952545) (lf 7379517368183718068248)) (node (node (lf 16174817457) (lf 1153012772662444070) (lf 16174817457) (lf 16174817457)) (lf 140752589668568) (lf 3522881) (lf 819741998700740638))) (node (node (node (lf 1188989884648439812) (lf 1080987063388209196) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 12953575583) (lf 62129856946281) (lf 878307491057238046)) (node (node (lf 7896026202252887867526) (lf 9371846814931498893376) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 59928820162629) (lf 17248985321) (lf 1080981571400237142)) (node (node (lf 128104984289417) (lf 1152996279988043784) (lf 128104984289417) (lf 128104984289417)) (lf 12691792317210304249880) (lf 3277079) (lf 954846689524023320)) (node (node (lf 31339772796967) (lf 1044931877553094704) (lf 31339772796967) (lf 31339772796967)) (lf 1925283) (lf 3457357) (lf 9371846796239801221150))) (node (node (node (lf 1433743) (lf 7896161322331974303790) (lf 1433743) (lf 1433743)) (lf 1153027620231119024) (lf 141303419347177) (lf 11275624524)) (node (node (lf 14563877001) (lf 1008916274136842312) (lf 14563877001) (lf 14563877001)) (lf 62127843418185) (lf 17181868268) (lf 8855148807692109463576)) (node (node (lf 1433647) (lf 1152999578522927118) (lf 1433647) (lf 1433647)) (lf 104576584825608356753915930) (lf 3375405) (lf 819747501761806366)) (node (node (lf 35737953558581) (lf 7969930289725995352120) (lf 35737953558581) (lf 35737953558581)) (lf 7449927751) (lf 3375457) (lf 95668786282540))) (node (node (node (lf 1728659) (lf 8265042163909842763828) (lf 1728659) (lf 1728659)) (lf 12027736542807803314182) (lf 1675403390463148084) (lf 954870335063883822)) (node (node (lf 303139) (lf 1107982273275625499) (lf 303139) (lf 303139)) (lf 1744981) (lf 1148553160883421374) (lf 1143997876691894296)) (node (node (lf 62125695688749) (lf 1153011673150816292) (lf 62125695688749) (lf 62125695688749)) (lf 15101321375) (lf 3506485) (lf 6641611579735509680158)) (node (node (lf 12416622761) (lf 1044953867785797700) (lf 12416622761) (lf 12416622761)) (lf 16175145161) (lf 3482023) (lf 105564391178304))))) (node (node (node (node (node (lf 1204359) (lf 1008916278968844360) (lf 1204359) (lf 1204359)) (node (lf 499763) (lf 1153040260453302340) (lf 499763) (lf 499763)) (lf 7449976939) (lf 3277175)) (node (node (lf 1482905) (lf 1144013269854945332) (lf 1482905) (lf 1482905)) (lf 48933166964805) (lf 2007269) (lf 900827140072210486)) (node (node (lf 1466531) (lf 7969732104954111623176) (lf 1466531) (lf 1466531)) (lf 16443449557) (lf 70926084087873) (lf 7822203197156533583896)) (node (node (lf 1369155863667154990) (lf 8560226089090658467876) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 1826975) (lf 3522871) (lf 7895990176750040891422))) (node (node (node (lf 4765048839) (lf 900819985864507436) (lf 4765048839) (lf 4765048839)) (node (lf 4362592303) (lf 8560262142076933308496) (lf 4362592303) (lf 4362592303)) (lf 132507192058031) (lf 92369916723224)) (node (node (lf 118208171548823) (lf 954863182198439990) (lf 118208171548823) (lf 118208171548823)) (lf 48933703852041) (lf 16577650871) (lf 1144024269602144328)) (node (node (lf 8486285992611741450374) (lf 936823494653018120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 53332287348821) (lf 17248821441) (lf 9371765728147973521432)) (node (node (lf 12282388627) (lf 828759093023277104) (lf 12282388627) (lf 12282388627)) (lf 942183) (lf 3260741) (lf 864777994974527518))) (node (node (node (lf 13490004103) (lf 8264961095818015064110) (lf 13490004103) (lf 13490004103)) (lf 12819226783) (lf 70926084186161) (lf 963877533244899358)) (node (node (lf 3825410071) (lf 1144019866924712000) (lf 3825410071) (lf 3825410071)) (lf 12249124504285802504260) (lf 16443449529) (lf 756691609017630744)) (node (node (lf 8560118009301034123400) (lf 8707836055084459556872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14564384921) (lf 3178789) (lf 8855392002071987912728)) (node (node (lf 65424633159703) (lf 9445705840024416354352) (lf 65424633159703) (lf 65424633159703)) (lf 7315693637) (lf 3424597) (lf 1144001175227039774))) (node (node (node (lf 1450127) (lf 7822239241346715402292) (lf 1450127) (lf 1450127)) (lf 565315) (lf 8892402629997261095088) (lf 131952670957680)) (node (node (lf 2080563215) (lf 1008923970718318668) (lf 2080563215) (lf 2080563215)) (lf 1712329) (lf 70927023792239) (lf 963862689435271192)) (node (node (lf 61026049777679) (lf 9445561710542689075222) (lf 61026049777679) (lf 61026049777679)) (lf 6510321749) (lf 3522861) (lf 963862689837924382)) (node (node (lf 1405154423445291032) (lf 114354578571332) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 16040927463) (lf 3539297) (lf 139649252048940)))) (node (node (node (node (lf 1597587) (lf 139649252048972) (lf 1597587) (lf 1597587)) (node (lf 417835) (lf 1044949469739221062) (lf 417835) (lf 417835)) (lf 1941613) (lf 3187075)) (node (node (lf 1237015) (lf 8855401024664405458996) (lf 1237015) (lf 1237015)) (lf 57729796874311) (lf 2023543) (lf 1080971125167358006)) (node (node (lf 125355601207458) (lf 792708305771692040) (lf 125355601207458) (lf 125355601207458)) (lf 48934106488855) (lf 17249067249) (lf 9371729699350954491928)) (node (node (lf 132503030849705) (lf 9076734923155465437220) (lf 132503030849705) (lf 132503030849705)) (lf 6510288977) (lf 3359035) (lf 7379508364282998194206))) (node (node (node (lf 10134610055) (lf 954868679756480556) (lf 10134610055) (lf 10134610055)) (node (lf 4228309023) (lf 9076770976141740277840) (lf 4228309023) (lf 4228309023)) (lf 17114718443) (lf 954870333587488792)) (node (node (lf 100615985488019) (lf 8855446061760190873654) (lf 100615985488019) (lf 100615985488019)) (lf 127557846040777) (lf 16577896665) (lf 131954482479180)) (node (node (lf 128104984289447) (lf 1107960283043233800) (lf 128104984289447) (lf 128104984289447)) (lf 53332287348761) (lf 3482023) (lf 7896071238244798824472)) (node (node (lf 31339638579237) (lf 96761721421872) (lf 31339638579237) (lf 31339638579237)) (lf 1876163) (lf 3211591) (lf 8855301933377975222302))) (node (node (node (lf 13490266249) (lf 7896071250339426730030) (lf 13490266249) (lf 13490266249)) (lf 1581121) (lf 111225898279994892218925104) (lf 11275624492)) (node (node (lf 3825410057) (lf 9371900858127027437632) (lf 3825410057) (lf 3825410057)) (lf 130856783577290) (lf 15638143161) (lf 6715326495137909162008)) (node (node (lf 15772016811) (lf 9445705818034183798792) (lf 15772016811) (lf 15772016811)) (lf 14564270233) (lf 3309861) (lf 9371909843336049639448)) (node (node (lf 135801968320663) (lf 972878680487919672) (lf 135801968320663) (lf 135801968320663)) (lf 6778560549) (lf 3424599) (lf 9371900839435329765406))) (node (node (node (lf 1450121) (lf 864790089602433076) (lf 1450121) (lf 1450121)) (lf 46734412161093) (lf 7986913395) (lf 98966985670700)) (node (node (lf 122058542669966) (lf 1144037459110920268) (lf 122058542669966) (lf 122058542669966)) (lf 16174948553) (lf 115457138711704186097745982) (lf 810731499300421656)) (node (node (lf 131403384938639) (lf 7674593222366639472676) (lf 131403384938639) (lf 131403384938639)) (lf 8523620447) (lf 3211569) (lf 864777994169057310)) (node (node (lf 106115288719529) (lf 972891874627551300) (lf 106115288719529) (lf 106115288719529)) (lf 16040911015) (lf 3195245) (lf 1008901985317683246)))) (node (node (node (node (lf 4630814725) (lf 1144031964371599446) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 1044953867785797702) (lf 1564843) (lf 1564843)) (lf 16175177963) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 7379562420672666271798) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 57729259986953) (lf 17114783987) (lf 954870336271843392)) (node (node (lf 10847144907794593103878) (lf 8560081958509419560968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 103367511432038939215151126) (lf 2105585) (lf 8855247886883911794712)) (node (node (lf 12953460905) (lf 9445561719338782097446) (lf 12953460905) (lf 12953460905)) (lf 123710025179345) (lf 3375425) (lf 9371756724247253647390))) (node (node (node (lf 1122313) (lf 1008916274136809516) (lf 1122313) (lf 1122313)) (node (lf 8523341855) (lf 9445831962804215513176) (lf 8523341855) (lf 8523341855)) (lf 17114718383) (lf 92369916772382)) (node (node (lf 6715326495144419672198) (lf 7896107289032050409536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1044953874766045320) (lf 17249001657) (lf 1080980471888609364)) (node (node (lf 128104447385737) (lf 1044909887320539144) (lf 128104447385737) (lf 128104447385737)) (lf 53332287234073) (lf 3227913) (lf 7896107267041817853976)) (node (node (lf 16443187381) (lf 1153018270220582960) (lf 16443187381) (lf 16443187381)) (lf 1892547) (lf 3375437) (lf 7896107270340352737310))) (node (node (node (lf 1171591) (lf 954858784151928878) (lf 1171591) (lf 1171591)) (lf 8657575985) (lf 132507192074449) (lf 100066833752118)) (node (node (lf 10268893321) (lf 8855446067257749012544) (lf 10268893321) (lf 10268893321)) (lf 130856783528078) (lf 1108019664322756792) (lf 7822131139562495524888)) (node (node (lf 11068532859376786292772) (lf 972855590743736334) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 778267) (lf 3260711) (lf 92369580294174)) (node (node (lf 9076626847213796245654) (lf 972878680487936056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676901) (lf 3342681) (lf 8855446048566051340318))) (node (node (node (lf 114361021612168) (lf 9371810779537410097204) (lf 114361021612168) (lf 114361021612168)) (lf 47833655336967) (lf 2007157) (lf 878307492130979886)) (node (node (lf 6510092319) (lf 8855446079352376918102) (lf 6510092319) (lf 6510092319)) (lf 16309215443) (lf 1153061708850118846) (lf 963853888912719896)) (node (node (lf 8781505959783715618958) (lf 90164651655204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101321431) (lf 3391797) (lf 963857187447603230)) (node (node (lf 12416639129) (lf 1098992666072973380) (lf 12416639129) (lf 12416639129)) (lf 16175145191) (lf 3285391) (lf 1008906383364194358)))) (node (node (node (node (lf 1543626759) (lf 1008901980485435436) (lf 1543626759) (lf 1543626759)) (node (lf 4362575917) (lf 1108004263508508742) (lf 4362575917) (lf 4362575917)) (lf 69826572574767) (lf 3506559)) (node (node (lf 100615582834835) (lf 8855301946572114755638) (lf 100615582834835) (lf 100615582834835)) (lf 57730333745221) (lf 17114783959) (lf 1144021520621748288)) (node (node (lf 100616656707719) (lf 7969822176946659196936) (lf 100616656707719) (lf 100616656707719)) (lf 1108004270019068054) (lf 17248952513) (lf 819738700165857304)) (node (node (lf 1080969475564880040) (lf 972868784883286054) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 140752589668560) (lf 3547567) (lf 8264961087021922041886))) (node (node (node (lf 9740205143286557491204) (lf 1144037459110920236) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 17114341567) (lf 62129856946257) (lf 900809546275553310)) (node (node (lf 7896026205551489900678) (lf 954868679756578880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12249052440094493458500) (lf 17248985305) (lf 1144031966183538774)) (node (node (lf 128105521160329) (lf 7969930263337716285448) (lf 128105521160329) (lf 128105521160329)) (lf 14564384981) (lf 3326231) (lf 963853888912982040)) (node (node (lf 31339772698647) (lf 1153018270220599344) (lf 31339772698647) (lf 31339772698647)) (lf 1990851) (lf 3490125) (lf 954849988058906654))) (node (node (node (lf 10671480967) (lf 8265105211006091182126) (lf 10671480967) (lf 10671480967)) (lf 140750441922744) (lf 132507057856721) (lf 116561320149076)) (node (node (lf 119309428007049) (lf 8855446071655795523656) (lf 119309428007049) (lf 119309428007049)) (lf 62128917192781) (lf 2097396) (lf 9371657641756916432920)) (node (node (lf 26941189316623) (lf 9445669792535699652622) (lf 26941189316623) (lf 26941189316623)) (lf 1827027) (lf 3391789) (lf 864783498035593246)) (node (node (lf 31339772813337) (lf 9445669815625443835960) (lf 31339772813337) (lf 31339772813337)) (lf 7449927719) (lf 3408225) (lf 109962437656620))) (node (node (node (lf 1253523) (lf 9371846808334429126708) (lf 1253523) (lf 1253523)) (lf 98531217821732469624815622) (lf 13724904574675183108148) (lf 900827139937992756)) (node (node (lf 319523) (lf 1153035862406725659) (lf 319523) (lf 319523)) (lf 64327403610181) (lf 2105473) (lf 6641611576436974796824)) (node (node (lf 62126769446959) (lf 936838887815823396) (lf 62126769446959) (lf 62126769446959)) (lf 1827031) (lf 3522869) (lf 6715398556030482104350)) (node (node (lf 106115288604825) (lf 1062968266563715140) (lf 106115288604825) (lf 106115288604825)) (lf 16175145129) (lf 3195253) (lf 954868685393788992))))) (node (node (node (node (node (lf 1335431) (lf 1080973873006903368) (lf 1335431) (lf 1335431)) (node (lf 499755) (lf 1153049056546455620) (lf 499755) (lf 499755)) (lf 16040960235) (lf 3309943)) (node (node (lf 1745049) (lf 7896161325630509187124) (lf 1745049) (lf 1745049)) (lf 57729259987013) (lf 2007253) (lf 107214598144054)) (node (node (lf 1351717) (lf 747672309497905160) (lf 1351717) (lf 1351717)) (lf 134154915848402) (lf 2105599) (lf 7895990173451506008088)) (node (node (lf 1369155863667154988) (lf 8707800041680603316260) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 17114587295) (lf 3178809) (lf 8264925058224903012382))) (node (node (node (lf 9597689991) (lf 1008906378532012076) (lf 9597689991) (lf 9597689991)) (node (lf 4362592287) (lf 8707836094666878156880) (lf 4362592287) (lf 4362592287)) (lf 17114734831) (lf 878307490654584856)) (node (node (lf 100615582834823) (lf 963870381587398710) (lf 100615582834823) (lf 100615582834823)) (lf 57730333745161) (lf 140204310192311) (lf 116561319460940)) (node (node (lf 8486322021408760414342) (lf 972852292208853000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 48934106603593) (lf 3187075) (lf 7379562404179991855128)) (node (node (lf 16308953267) (lf 828759093157494832) (lf 16308953267) (lf 16308953267)) (lf 942187) (lf 3293509) (lf 7822284265248361283614))) (node (node (node (lf 110511187370119) (lf 7379562416274619760686) (lf 110511187370119) (lf 110511187370119)) (lf 17114325167) (lf 62129722499121) (lf 1008913529518686238)) (node (node (lf 5972893719) (lf 7896161332227578953792) (lf 5972893719) (lf 5972893719)) (lf 16040845521) (lf 17248887001) (lf 711652306961285144)) (node (node (lf 8560118009301034107016) (lf 8781623031379431981064) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564368537) (lf 3195173) (lf 9371900836136794882072)) (node (node (lf 93696104730989123407855638) (lf 8781713125362212110384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315693605) (lf 3473749) (lf 7896161313535881281566))) (node (node (node (lf 1712271) (lf 8264961099116549947444) (lf 1712271) (lf 1712271)) (lf 581699) (lf 9445818464107209818288) (lf 131954482937968)) (node (node (lf 104464276177038) (lf 1080981565829988428) (lf 104464276177038) (lf 104464276177038)) (lf 16175079633) (lf 115457138711704186634747998) (lf 1008898685709058072)) (node (node (lf 91277957943850287122169894) (lf 972859988790247446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6510321741) (lf 3359023) (lf 1008898686111711262)) (node (node (lf 1405158271937331224) (lf 118753161953348) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 16577798375) (lf 3342691) (lf 810743601713020974)))) (node (node (node (node (lf 106663500726406) (lf 963886879764824148) (lf 106663500726406) (lf 106663500726406)) (node (lf 1007659) (lf 1098992666072973382) (lf 1007659) (lf 1007659)) (lf 62129722466349) (lf 3219847)) (node (node (lf 30238650343447) (lf 8855446060660679245876) (lf 30238650343447) (lf 30238650343447)) (lf 44535120453641) (lf 69826975031351) (lf 900825489529700416)) (node (node (lf 1026919682362613922) (lf 792708305905909768) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 65426781003847) (lf 17249067201) (lf 7084360455804573614104)) (node (node (lf 12953460911) (lf 9445669804630327558180) (lf 12953460911) (lf 12953460911)) (lf 8657838169) (lf 3391803) (lf 810734799445983262))) (node (node (node (lf 11208351879) (lf 963875879145439276) (lf 11208351879) (lf 11208351879)) (node (lf 8523341879) (lf 9445705857616602398800) (lf 8523341879) (lf 8523341879)) (lf 16040943791) (lf 1008913529116033048)) (node (node (lf 118208171532435) (lf 9371954895824997842998) (lf 118208171532435) (lf 118208171532435)) (lf 118761216090248) (lf 16577896633) (lf 139651063988300)) (node (node (lf 128105521160359) (lf 1152996279988027400) (lf 128105521160359) (lf 128105521160359)) (lf 53332287332425) (lf 3547567) (lf 8265006119719660945432)) (node (node (lf 64325255864357) (lf 936845484885573680) (lf 64325255864357) (lf 64325255864357)) (lf 1876131) (lf 3260743) (lf 9371810767442782191646))) (node (node (node (lf 900812294652502150) (lf 8265006131814288850990) (lf 900812294652502150) (lf 900812294652502150)) (lf 4362543153) (lf 132507192107241) (lf 13087604780)) (node (node (lf 5972893705) (lf 8265105220901695832128) (lf 5972893705) (lf 5972893705)) (lf 122059750981774) (lf 1153056760913527000) (lf 7084261376612771282968)) (node (node (lf 128654538793122) (lf 7674584203072756809742) (lf 128654538793122) (lf 128654538793122)) (lf 761931) (lf 3326245) (lf 8855446045267516456984)) (node (node (lf 7010591510958326464662) (lf 1044936275599589432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906709733) (lf 3490135) (lf 8265105202209998159902))) (node (node (node (lf 1712265) (lf 7822284277342989189172) (lf 1712265) (lf 1712265)) (lf 97926681115943860034904130) (lf 16577896691) (lf 109964249595948)) (node (node (lf 999903581552427150) (lf 9371909876321398472788) (lf 999903581552427150) (lf 999903581552427150)) (lf 16175079633) (lf 115457101795695841518534718) (lf 819738698689380376)) (node (node (lf 7010555477762724118670) (lf 7674638258362913259556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510338079) (lf 3244337) (lf 900806791724892190)) (node (node (lf 106115288719513) (lf 1044949469739221060) (lf 106115288719513) (lf 106115288719513)) (lf 16577781927) (lf 3244397) (lf 864790095776448564)))) (node (node (node (node (lf 1105927) (lf 1080987067146436704) (lf 1105927) (lf 1105927)) (node (lf 1466539) (lf 1062968266563715142) (lf 1466539) (lf 1466539)) (lf 16175177957) (lf 3408255)) (node (node (lf 84023517546404981246148614) (lf 864791189114060854) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 48933703852101) (lf 16577880279) (lf 963877535526600768)) (node (node (lf 10847144912192639614982) (lf 8707655911099364409352) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1108007568621101266) (lf 2105569) (lf 9371756720948718764056)) (node (node (lf 132504104607913) (lf 936839987327434790) (lf 132504104607913) (lf 132504104607913)) (lf 141302345490641) (lf 3408193) (lf 7084369466302363254814))) (node (node (node (lf 1188963496369373188) (lf 123151745384492) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 12953575607) (lf 9372026984762366017710) (lf 107212987269150)) (node (node (lf 7895918115861830975622) (lf 8265042170506912530496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1663051) (lf 16577798361) (lf 1144030866671910996)) (node (node (lf 101716705222793) (lf 1098953083654291464) (lf 101716705222793) (lf 101716705222793)) (lf 12691792317210438565960) (lf 3293449) (lf 8265042148516679974936)) (node (node (lf 1098979476296319140) (lf 936845484885590064) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1892515) (lf 3391821) (lf 8265042151815214858270))) (node (node (node (lf 11745353871) (lf 963865983540887598) (lf 11745353871) (lf 11745353871)) (lf 96718788228421268288241712) (lf 132507192074417) (lf 105564391891008)) (node (node (lf 14563877015) (lf 9371954901322555981888) (lf 14563877015) (lf 14563877015)) (lf 1712209) (lf 1040507) (lf 7895918115857467949080)) (node (node (lf 11068532865974057410602) (lf 1152999578522910734) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 680011) (lf 3309863) (lf 783718704742776862)) (node (node (lf 9076653869361651826838) (lf 1044936275599605816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443547813) (lf 3359067) (lf 9371954882630858309662))) (node (node (node (lf 1237139) (lf 900818886621462580) (lf 1237139) (lf 1237139)) (lf 12027736550504451858498) (lf 1675403390463279188) (lf 900827139535339566)) (node (node (lf 6510092313) (lf 9372026971011221946454) (lf 6510092313) (lf 6510092313)) (lf 14430134419) (lf 1153061708849987774) (lf 1008889885857513496)) (node (node (lf 1450033) (lf 936838887815807012) (lf 1450033) (lf 1450033)) (lf 1843423) (lf 3424565) (lf 1008893184392396830)) (node (node (lf 106115288703145) (lf 1107999865461932100) (lf 106115288703145) (lf 106115288703145)) (lf 132506789404873) (lf 3375473) (lf 1080963977402253366)))) (node (node (node (node (lf 2617368583) (lf 864790088797028396) (lf 2617368583) (lf 2617368583)) (node (lf 4094074925) (lf 1153040260453302342) (lf 4094074925) (lf 4094074925)) (lf 69826438291503) (lf 3539327)) (node (node (lf 118207768879251) (lf 900819986133090358) (lf 118207768879251) (lf 118207768879251)) (lf 48933166948361) (lf 17114783927) (lf 963880284506996808)) (node (node (lf 100617059360903) (lf 8560117987306438590472) (lf 100617059360903) (lf 100617059360903)) (lf 1108007568621101206) (lf 17248821441) (lf 7896026202248525037592)) (node (node (lf 3691421747) (lf 1153012772662460454) (lf 3691421747) (lf 3691421747)) (lf 140752589619408) (lf 3178821) (lf 8855256897381701435422))) (node (node (node (lf 1188989885655097350) (lf 7084360467899201519662) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 12819292335) (lf 62129856946225) (lf 900827138461597726)) (node (node (lf 7896026205551422750854) (lf 963875879145537600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12249124497688531386436) (lf 17248985273) (lf 1080987066810892384)) (node (node (lf 6789194545579406164104) (lf 8560226073697495678984) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15101272279) (lf 3178785) (lf 1008889885857775640)) (node (node (lf 65424767508519) (lf 7969930285327948841008) (lf 65424767508519) (lf 65424767508519)) (lf 1990819) (lf 3539277) (lf 963857187447865374))) (node (node (node (lf 11745222791) (lf 8855446057362144362542) (lf 11745222791) (lf 11745222791)) (lf 140750441922736) (lf 141303419314385) (lf 117659019796566)) (node (node (lf 972878684850667656) (lf 9371954905720602493000) (lf 972878684850667656) (lf 972878684850667656)) (lf 62128917192777) (lf 2097388) (lf 92369177640984)) (node (node (lf 61026184060967) (lf 9445705821332718682126) (lf 61026184060967) (lf 61026184060967)) (lf 1827019) (lf 3440941) (lf 900812295054622750)) (node (node (lf 35737953558553) (lf 9445705844422462865464) (lf 35737953558553) (lf 35737953558553)) (lf 7986798663) (lf 3473761) (lf 11274911788))) (node (node (node (lf 12147957907) (lf 954862082686812212) (lf 12147957907) (lf 12147957907)) (lf 12027736550504384708614) (lf 1675403389523623988) (lf 1008913530995081268)) (node (node (lf 1351843) (lf 738665110243147784) (lf 1351843) (lf 1351843)) (lf 12544200349672429731908) (lf 70927023743073) (lf 6715398552731947221016)) (node (node (lf 62126769446957) (lf 972867685371658276) (lf 62126769446957) (lf 62126769446957)) (lf 17114587351) (lf 3359031) (lf 7084333437505344225310)) (node (node (lf 12953526441) (lf 1071975465952673860) (lf 12953526441) (lf 12953526441)) (lf 132506789159081) (lf 3277173) (lf 1008911880922333248))))) (node (node (node (node (node (lf 1597575) (lf 1144024267790205000) (lf 1597575) (lf 1597575)) (node (lf 516147) (lf 1153055653616320580) (lf 516147) (lf 516147)) (lf 15906726091) (lf 3342711)) (node (node (lf 1745077) (lf 8855392017465150701620) (lf 1745077) (lf 1745077)) (lf 40136939708425) (lf 2007221) (lf 954870335600754742)) (node (node (lf 10773348923200854310916) (lf 747672309632122888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1761367) (lf 17249067249) (lf 8264925054926368129048)) (node (node (lf 106114751783081) (lf 8781587017975575740452) (lf 106114751783081) (lf 106114751783081)) (lf 1843297) (lf 3211577) (lf 9371729702649489375262))) (node (node (node (lf 10134560903) (lf 900825483422728236) (lf 10134560903) (lf 10134560903)) (node (lf 8523358271) (lf 8781623070961850581072) (lf 8523358271) (lf 8523358271)) (lf 140203907735727) (lf 900827138058944536)) (node (node (lf 118207768879239) (lf 1008906378532192310) (lf 118207768879239) (lf 118207768879239)) (lf 128107132035209) (lf 9372058511608756486326) (lf 117660831105100)) (node (node (lf 8486322024707295297670) (lf 1044909887320522760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48934106603545) (lf 3350935) (lf 864774696439644184)) (node (node (lf 8929043885775664726162) (lf 7674674293757002055728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 106994141370981130044981282) (lf 3342661) (lf 7896071241543333707806))) (node (node (node (lf 11342651529) (lf 864786791067549742) (lf 11342651529) (lf 11342651529)) (lf 17114325151) (lf 70926083956785) (lf 1080971123556745246)) (node (node (lf 48929945346057) (lf 8265096213702441074752) (lf 48929945346057) (lf 48929945346057)) (lf 16040730767) (lf 17248886969) (lf 6420178589958019465240)) (node (node (lf 1400875) (lf 9002983960264349253640) (lf 1400875) (lf 1400875)) (lf 15101272265) (lf 3227941) (lf 8265105198911463276568)) (node (node (lf 101717107859607) (lf 101159767932984) (lf 101717107859607) (lf 101717107859607)) (lf 7852564549) (lf 3490133) (lf 8265096195010743402526))) (node (node (node (lf 11879440521) (lf 9371765743541136310324) (lf 11879440521) (lf 11879440521)) (lf 1663171) (lf 9445818464106941382832) (lf 139649252352126)) (node (node (lf 122056462221454) (lf 1144031961552699468) (lf 122056462221454) (lf 122056462221454)) (lf 1843409) (lf 115457138711704186634747966) (lf 1080956279747117080)) (node (node (lf 97318524477583) (lf 972859988790263830) (lf 97318524477583) (lf 97318524477583)) (lf 6241820749) (lf 3457327) (lf 1080956280149770270)) (node (node (lf 1405158271937314840) (lf 127550328717380) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 15638257831) (lf 3178857) (lf 900815594260594734)))) (node (node (node (node (lf 2483101701) (lf 1080980470076670036) (lf 2483101701) (lf 2483101701)) (node (lf 94905178124558540946620442) (lf 1107999865461932102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 13429734148749317144620) (lf 3416479)) (node (node (lf 47832447000599) (lf 9371954894725486215220) (lf 47832447000599) (lf 47832447000599)) (lf 57730333745223) (lf 13798732086116386390070) (lf 900827140743299136)) (node (node (lf 125356406513826) (lf 7674638242969750470664) (lf 125356406513826) (lf 125356406513826)) (lf 65427317907527) (lf 141304358904001) (lf 810731500911099928)) (node (node (lf 132504104607919) (lf 9445705833427346587684) (lf 132504104607919) (lf 132504104607919)) (lf 8657838161) (lf 3522875) (lf 8264952079822667284510))) (node (node (node (lf 11208417415) (lf 1008911876090232876) (lf 11208417415) (lf 11208417415)) (node (lf 4228243487) (lf 9445777915210640457808) (lf 4228243487) (lf 4228243487)) (lf 17114718439) (lf 1080971123154092056)) (node (node (lf 118208171532423) (lf 900825483691229248) (lf 118208171532423) (lf 118208171532423)) (lf 127557309112456) (lf 17249001705) (lf 963886881576763476)) (node (node (lf 128104447402121) (lf 936823494653034504) (lf 128104447402121) (lf 128104447402121)) (lf 53332287332377) (lf 3178761) (lf 8855301930079440338968)) (node (node (lf 11363716799950966136882) (lf 972874282441408560) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 1925351) (lf 3293511) (lf 900806791993557022))) (node (node (node (lf 1171471) (lf 9371810776238875213870) (lf 1171471) (lf 1171471)) (lf 70922862534705) (lf 132507192107185) (lf 95668787241006)) (node (node (lf 5973155865) (lf 8855401031261475225664) (lf 5973155865) (lf 5973155865)) (lf 130855844003982) (lf 1153056760913526968) (lf 7379409281792660979736)) (node (node (lf 59926672416805) (lf 9076590795872761413646) (lf 59926672416805) (lf 59926672416805)) (lf 778323) (lf 3162407) (lf 9371954879332323426328)) (node (node (lf 9076653869361651925158) (lf 1153022668267094072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15638241445) (lf 3178841) (lf 8855401012569777553438))) (node (node (node (lf 1712305) (lf 8265006135112823734324) (lf 1712305) (lf 1712305)) (lf 97926681115941660810297348) (lf 16443662515) (lf 123158389325868)) (node (node (lf 4362330137) (lf 8855446078252865290324) (lf 4362330137) (lf 4362330137)) (lf 5839167571) (lf 141304358887615) (lf 864774695634173976)) (node (node (lf 8781505959783715651750) (lf 7674674287159932289060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8523604055) (lf 3309873) (lf 86866519228446)) (node (node (lf 12953526455) (lf 1062963868517138500) (lf 12953526455) (lf 12953526455)) (lf 1908841) (lf 3342701) (lf 1008905283852566580)))) (node (node (node (node (lf 2617319431) (lf 1144037461929738336) (lf 2617319431) (lf 2617319431)) (node (lf 12752142506) (lf 1071975465952673862) (lf 12752142506) (lf 12752142506)) (lf 131957302051044) (lf 3441023)) (node (node (lf 84023517546408279848181766) (lf 7822284278442500816950) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 57729796874309) (lf 16577880247) (lf 1008913531800387648)) (node (node (lf 100617059377319) (lf 828737102790721544) (lf 100617059377319) (lf 100617059377319)) (lf 999917878962176150) (lf 2105537) (lf 7084369463003828371480)) (node (node (lf 16174686377) (lf 972868784883269670) (lf 16174686377) (lf 16174686377)) (lf 123709958062288) (lf 3473729) (lf 7379517371482252951582))) (node (node (node (lf 9740205143286557491204) (lf 1008923970718318636) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12953575599) (lf 1974385) (lf 878297595452440606)) (node (node (lf 7896026205551489900690) (lf 8855337980866691924032) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1925323) (lf 16577798329) (lf 1008923977362178134)) (node (node (lf 128105521225897) (lf 1107960283043250184) (lf 128105521225897) (lf 128105521225897)) (lf 12691792317210438467608) (lf 3326217) (lf 8855337958876459368472)) (node (node (lf 1499191) (lf 972874282441424944) (lf 1499191) (lf 1499191)) (lf 1925315) (lf 3440973) (lf 8855337962174994251806))) (node (node (node (lf 1302671) (lf 1008901980485681198) (lf 1302671) (lf 1302671)) (lf 106115624272048) (lf 141303419363505) (lf 107215269986368)) (node (node (lf 12416393353) (lf 9372026958916594040896) (lf 12416393353) (lf 12416393353)) (lf 53331750395977) (lf 17181868268) (lf 8264852997332330070040)) (node (node (lf 11068532865974057410596) (lf 972855590743752718) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 679963) (lf 3326247) (lf 810740302507048990)) (node (node (lf 1515577) (lf 1153022668267110456) (lf 1515577) (lf 1515577)) (lf 7047274567) (lf 3318163) (lf 9372026940224896368670))) (node (node (node (lf 1466515) (lf 7896107282434980642868) (lf 1466515) (lf 1466515)) (lf 12027664485213765386246) (lf 1675403390463279156) (lf 107214061273134)) (node (node (lf 158336117375000) (lf 9372026976508780085344) (lf 158336117375000) (lf 158336117375000)) (lf 8929188018558074372242) (lf 1153061708313116862) (lf 1080947480969183256)) (node (node (lf 35737416622125) (lf 972867685371641892) (lf 35737416622125) (lf 35737416622125)) (lf 17114603743) (lf 3473717) (lf 1144001175226777630)) (node (node (lf 12953526453) (lf 1153035862406725700) (lf 12953526453) (lf 12953526453)) (lf 15638257865) (lf 3457393) (lf 900825489865244736)))) (node (node (node (node (lf 4764852231) (lf 98961147199532) (lf 4764852231) (lf 4764852231)) (node (lf 1564735) (lf 1153049056546455622) (lf 1564735) (lf 1564735)) (lf 110621361578709332567834670) (lf 13087604771)) (node (node (lf 87421443301511) (lf 8265042165009354391606) (lf 87421443301511) (lf 87421443301511)) (lf 57729259970569) (lf 16577781975) (lf 1008916278633300040)) (node (node (lf 127005875364007) (lf 9445561702846107680776) (lf 127005875364007) (lf 127005875364007)) (lf 1108007568553951382) (lf 17248952545) (lf 8264961083723387158552)) (node (node (lf 12282405043) (lf 7969930279830390702118) (lf 12282405043) (lf 12282405043)) (lf 843877) (lf 3195205) (lf 9371765731446508404766))) (node (node (node (lf 10268778631) (lf 8264952088618760306734) (lf 10268778631) (lf 10268778631)) (lf 12819292319) (lf 70926084202545) (lf 107212987531294)) (node (node (lf 1253401) (lf 1008911876090331200) (lf 1253401) (lf 1253401)) (lf 12249124504285802504266) (lf 16443580633) (lf 1080987068958376032)) (node (node (lf 8560118009301034123428) (lf 9445669789237164769288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14564384969) (lf 3211553) (lf 1143997876692156440)) (node (node (lf 65424767508503) (lf 8781587024572645507120) (lf 65424767508503) (lf 65424767508503)) (lf 8929278100447367282850) (lf 3375445) (lf 1008893184392658974))) (node (node (node (lf 11745353871) (lf 9371954891426951331886) (lf 11745353871) (lf 11745353871)) (lf 140750441873584) (lf 141303419314353) (lf 123156577935456)) (node (node (lf 253979) (lf 1080980466318344268) (lf 253979) (lf 253979)) (lf 15101206729) (lf 1999084) (lf 864783497632940056)) (node (node (lf 61026184060943) (lf 7674584207470803320854) (lf 61026184060943) (lf 61026184060943)) (lf 1728715) (lf 3457325) (lf 92369580556318)) (node (node (lf 35737953542169) (lf 9445795916415010439224) (lf 35737953542169) (lf 35737953542169)) (lf 7986798631) (lf 3490145) (lf 123156577386540))) (node (node (node (lf 1482899) (lf 963869282075770932) (lf 1482899) (lf 1482899)) (lf 1646665) (lf 2007283) (lf 1080971125033140276)) (node (node (lf 1368227) (lf 738665110377365512) (lf 1368227) (lf 1368227)) (lf 12544308438262711230546) (lf 70927023743041) (lf 7084333434206809341976)) (node (node (lf 11216124835161333678124) (lf 1153011673150832676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14967038111) (lf 3424567) (lf 7379481342685233922078)) (node (node (lf 12953526425) (lf 1098997064119550020) (lf 12953526425) (lf 12953526425)) (lf 15638012073) (lf 3211639) (lf 954873083440300104))))))
set_option maxRecDepth 524288 in
private def p15769 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24040688095131612bc4c680370002006c1c6853b03aa0cda01bc30b01a200dc29b85910ba614ba01dc96f002a059c017896b14f2032c01d416792de099400a895f096a12fc4c5898907ba0c440df81d308d604b2092c3cd080a113420b40d384ca14d204ac1bf0129031e1ef803d08d612440b585568187128c04940338126030c38c4021806624044c1897b018e04ec26584b7098226044c58989061211ac010895f0a6225ac0118a7b0b5618342fd8975078e0bec23a402187ba099401081d30b5e175c3028491036e070c4b580ff14a1031e4bd896f02ce031c1ff83f705522604092896b019e2604069896f039226044b784af131a0e74128838d0e5a01ac12f412592de033c07f81250396262c18483dd036e099413a40c792f6059c069869d12d6031c02641c98aaa262a063c96f01a607244c08139018e262c25780cf12da25bc4c6824f04be1c92063c023018d1a76097804c839312d44c5804d025e25ac011803d0392155a2aac3e100460c240de855514f509d613a85558b5e16a42eb860b0c0a173c248852f08d61a720b3c96f12f609944af802102ce0aa44c0830b0aaa25ac29ac3e1037614d22aac55512f6257c0b382a913020c2c4b780c907ee0ffc07f81250b621b8a34ec989097226322aac04902cd07562c885d282cf25ec4af802112de059c05f80c9130212d44c5804d025e15544b5416792be25bc4bd816712d606ec34e8719012612d425181d513011a764b781bb07c2008413280d913020c2c29ac53504f5059e097804d07ce04bc07f812512f603642d8895f01b22604185869d07ce04bc07f8125024608f44b7898702ce25b4006824d00ee22cc0e88a4f895e097a4c3c95f129a039407187b28b63128c18d45698ad2153a096c5af025a1242063ca7b018e00f201dca7d007500f607d803c8adf100c208416782ce293a2aac2650386074c29ac115018f15542d74033818e00ca066c0cd0a5f0e3419b40c7818e25ea1cfc3c712e909de24983be838f006453d40c7873e2a0a04ac0c707ba02520b5c5910c0d04b62eb8604812b0064132830b04f616a42d6860b0be614bc29c8094824f03ec00b803d87be29a2019c97b006629fc4b5403392f600cc4c180ff07ce00f44b784cb038e04b425b898112be04944c5831b018e0c440b5403d87ce03fc4bd8019079a2a044c080d1007a14dc29a85910bae16c42b78a7b131612bc4c68277024a049c09583fb02b225b41278183087e261c543c405082d2a064bd8a79096a2a0213bca7b1316099413b4a85849a07920a5c14b042d0356008831c8067260c4bd80d500652a0e53c8a609503262c1ee8a60822b03ec1f081148a630f9c0e340d5803229e401c85370b2216c4298860d0bf6099425a898b03a6257c25f898908d611d423b82f9035201d406a808894ff006453c8a7d007126160ad811284ef072c13b895e806726144bd8981006625ac00c80cd007a29f629b81c98b2216c42774033930225ec07f83e7006604b40e3812512be072418580c7063605ae0f986e280670f9c07f898112f60064019896f01a200f429b85350b22175c2d8856f14f6262c53e895f03960494093812b02b225b4126818300e610f40b5898694fb25ec4c0826504ef0c2c13b4a7b84ca0f74184827a8aab175c2aa4a5f805e25ac4bd83e1004e24041488015019a297a53cc01112e929de0ae8112863b098c1e382fb04dd0c6e18d835b0639025604a800100751cce1e0897483ab0c2c39941d387ba0c4413d409383a608440ea401b8036038c0494a7585ce0e5a2e6c37b06290b961728375073502ee1c0842509e102de12285cc800702ec00180b689e71274279455f8bf2157a2b1c59b0ac50fc61eb83f094df101421a41cd847a07322f3c523073910e65138a23087228922adca6f0ab514961f885250bcd29ce03a808894e30dec1b04a6f8c1e18521f6c3ed024d163e30e820f0b36163a536c1c50aff185c304857e8bdb090c2f64a6b8c1a17ea52fc27914be00f2530c01914c129a60de81148a4b14942d4827889df0f8413cc26504f105a60b484ef0869299e132802304f529962a485fd8be617f21f5c0ff07d60efa531ca3f0a5d15b6300856c8ad3182c2b44a6184ca09e401c8a5f8b52182c29745c38c12170a52ec22304a9295e30585a88e6f22dc3db80ef0e6d041e07c8106872f0dd41cb451183c613de2a7860b0b0912961c2824709ed0dde1be84a509e90d3611d83770a2213d41f484dd080a11b2161c37714ad0af615e834d0585296e1b1832d0721296624284de94af144452ac23b09ed11b626d84dd08da0f441df4a539472176227cc24509f1071e07f81c7025a0492279c24109e529461f38124949f03fc1f3812b024529360cf81ce8b0f15142c345898be616222f8c60b0be1151630685448a9b01dc10b45278a4e1532525c3d3082d29261f681248c23020400645ed8706017c07545cd870210cc27b457b8c0217b2296c52d0af5167e306859e8b97183c2ad45a58bc21732294c5290b95152e2d285d70a9517de2cf860d0ba117d622486110c2617d2295c52b0bed291e0808103042d15ce3078572948b099c134836094870bbc1894a418d9e020c3c54a3f8c16153a51ec61d147709542ccc52d0b31159e2fc85668acb184c2b24a398c26184251bc1f504ad28d630886130b25) (q (ReplayFast.packedGroup 6 0x96c0fe875c8b231db406987a10afa16142c5c48509b516163bf84fb0a3614243db87b9081a0b6c0bc841b06d60dcc287457d8a2e13b20a2c0d30f42145c0a2452d829205e40aa4145828a134e20584dc828b136c23985730b96034c3d0876d09a6075c0d981450f15134e12f825b02ea08dc2c28154828b05140d78175033a097411a8796840f086c0a2859504aa08241038155035e082e132855c828b172c2b9820a81a715f4296858b01a61db43da87b70eba140c023820101ba01d404287b1028a1ecc191836905de16420a2c63d0c76029c00640d38b1614b405f8a41035216a43ae80470402065c1fd80dd02860514069810f07aa134a2d4c52d0b1618f431d875d0322011c10083fb01ba050c03a81190019162e2be87b50a5a1db41908343068a1ecc3d8836905de162c2c8459b84020fec0a2459186c602fc10d863d0c76290403d87af001a16443db817d081a0b6c1c885db0bc6172c06c859902ae055417f8209035a09522c8c3630c7a18ec28984db09ba11cc241847f08260bfc1df80d90bb60e4416a858d80a61084065458b8afa1ed427d85010a061ee43db84db095602ea2c2c1490efd15f628c852d8d9e03d43da857d0d9e16143b6821b0a2a1ebc367876d09b613742058473067a121c24287b30f161ec419382ef06ce0bfc2e285c90abe14b4105c155041606ba2c2c1df0f1614542c1c48709b515fe1e88a868afb092c36780f50f6a1db40be85570e6d15d611382f68aaf147c172455583fe14da2a7c05902d91496290852486271394189454b88360b3a2a0c1af0a5a172229dc1c50afe0bda28cc34914e90bb628c82ed073914e634780f30d4114de28b825e8a6b0bc418b45318a4214be0ff825e8a47148c1a483988737106c287439986ea0e62173c37505ce0e6a292c1f704bd143e2fa82ce89df1354246819d09dd13e611a81ef04b50dce11882330efd0cf61b9833d073113be2c7833689db063411b825c89d7123417b44e983f6139e0c9825e89cb169430d44cb822e05b20f6c23503da096a0f1c3f7035a078a07dc3e101f512fe2298400892300842b881ae88eb00842ac815483770f2c0dd446f88de069a22fc56d030105360a6821687bf003c01c43db82520f7a063c3db018d0fde0d683c901f1078e2c381e283cf09340f343f182660f7a1f6c2f114e1035e1e581070a96035a1efc3cf02150f762c7833885f3118420041bb8026035c07c82f903750f5e10b83c1881205321d3c23904b90e7e52b81c686ef07cc049435d8706039a136c35b06be0b32131c26304da25f21acc52104bd0d361c1824701d50b0e11f838301d509b6140897684c70a541448972812b005c04a4015837a00520b4c45702d104261a682c281f303e4084411384c609b207dc0fb02250ce626a84e6866f135427642f789aa13a2168c4d509c90b3e26a84ea8553166c2c1427d8bc2177a13dc5e10b8d09e62f085ba84eb164429b426f8bf216e2132c6090ae9072630781c8841f183c2da41cb8c26072a0f2c6130af90756300854083a717941d341cb8baa0d620e4c58d041d04560118114838f008c277414d82020532091c0ff0245043e07e810e821b03f4086410b81fa042a0d3c103034d070e13482f682cf00bc0b3403b870200ea04bc24106ed007e10a8213039d00064bd8001012e007c030894c8133026400641bf863a17dc19c41bb835202220b5c5910aad04b61be84f8800300044bd812d050a25d2096c975025a25ea0b3c0ff03962922096c00107820f5c29240c986be0c7a04bc9010002025c06440e38bb6036630785c081af098c13740c992f603242d785d70bd2035a064c9010032032206bc0010e660fc2069c02f01fe072c1f640c980020f5c13c40c781f629da04bc29f12e900ee21984f8806b035c026402994c600d2012c13908be100200ac017018d00064c1897b04ca009400a80971202009c014895f12d60f84000896f099612dc26089811316262418581c3007500064bd80010192009404b8901005225ac013895f037625ec1f0801504ca260c25a84bf13162624188803b88d6124401d8602812f025c4bd40cd8c1a17aa012c97b0002260c01284cb019100964bd8001004a03264c0828312e900964b7897b000209fc4c18097120203244b681390049032e167835d05a103264c184bf131213144c684b51316032c064896a8197093c23583dd004606f401e85510aae153c30685910c1617ec3038585092207840f28311035202fc4af8075073e022417c84748193260c000827f025e009204bc001050e25d204ac1bd0a2200f201dc5f30b5a09f201bc54f0c161614542402581b20132010c6130b16083a000c021002a260c4bd8001004a009c014895f12d60f8426584b7098226044c58989061629ec23581c3025900ce11d850f04b900964c18021000225ec48084cb098e12dc4c0898d1316071c18485a90c16173c066401b81f62612000c97b04ca00544b78001004e00a4012895f12d625340dd83e1006e00cc4c080c9003500ce4b5896f12be06ec15484b5006500de014896b07c225bc013895f037600944a68265002a02fc06c898100370c2c13d85ad0be614e40718096800325bc4bd8015120200ec4c0800112d6006c4af8a5f1301006e18580d2800325bc480897b00760054017802d12be25344bd89810616) (ReplayFast.packedGroup 6 0x135a277c1fd04b106e60dc8843045a217a1ffc3ff028511f60ce8898845308a420d836f09dd11e6116848d14da03b21e7c3cf0219096e0fb825a874311f41d0847882a3086c0a8460b870629121fac5cb02a90b861ee84de855f0b841fa82ae85670d2c15945f58bea1ff22fbc37b0bed177e017817082df040407f816e8863177c3054337891a0cda216c42d08620efa305c171023a00320d9c1b309b51826243850509b5159617a83608a97067c2a543dd836a0f4c2de40218462159401041b9845208c4456409f813e0d72074c285125d00ae074802b01d502ce51c80ec804f009c0594161837208a40de816107b918161a180dc8c0712e40a0460185f6273a2fdc36f093117e61938a428bef09b418b45f58dca07743f945f3890e05ca05bc505016d17ae20581548bd3291423645e5814e0c6a2f0c26b0579068608181a0804300840b24099813e026202dc05b0019177e02e800c8baf01fc00645d5867e0c6a10ac215036916f608581b48b771af435f83be825b126c09641a183420032285c50b094916ce13382ca8a9708fc10b44a1877e125c08f81ce892f125c25083be873708c41cd44eb89fe16ea0c3c207030d1266118854a81af0da42de401d8026035a00dc01d003507361b881cc81db08b407643538702126207dc02301f5035614e80d480bf0e0c02f433987a6043a0d8c1b10b65073611982f68383045c0e640ed86de13aa02fc24300be03b2010ca39059e0ce41a981c10041174e28d825c8b8f0e0c2e0c05701d516f61918a42899708f426545bb844e106c0bd850e8b73121c26c44a5884a129224cc42f093213c22dac49b09e109de24c827687cf0f441f345b380ee11ba0ddc59f0a8a06ea2d7c0130796041a2d6c129045d16a607880ef0d2d166e1e78461026210022c8c55f0b2d15c624d831488bf145c12e43eb88be151a1f3c40507d5074e29381d282470f9c091446385d2118a1fec04b07fa0aba29cc14909aa055423a85591472159419b81c102c912261e88304815f144c26d84dd08fe1202056c0ad015e0032240c41508260efa102c48109120efa0abc36906d62342050c23f01420392051c37f0146039a0a9c157040a054a084c18b021103261bd80c905a514661b5836d0f5911c64f6893d050e282a1afc0f30c410d6e029835b06be0b4a084c11702e1034e02980ca80770424069803b040e061c17381090076034c1038515030d0916177832705fd081e07880f30e49061e45a80ef0e6900ee08480d30a3214e401d80f308e2061c04183d51006069e02381970b35061e0c3808310f1061e41988db11b210340be847304361a7c0d4807b001a00fc2b8820709f613fc26e88dd07a211fc20b8405081213cc44f81a7033a085c0d782450aee061c428457183ae0764401889f014a046c06e84ab012511c601d80f3044a14e40b984708ac71274120838109e911c641988db02fa086c34f88d9081a020c26d807b10f213ec006803f08e209542ca85cb03f6055c42881051006072e1008189039511c60eb81d91006227c052811b01ba12c404941fb843605dc0fd41738a26136a01dc8af104e05cc01d840b081a22dc219c51309b90f561ea810e82e70874041886880771a34413853900f600340b9803a8397046409e4173807e0ba40298073032e1fda01dc8b50d1a14e403d800d007e02144588365116e05cc15a835500a600ec422852d0aba15842e1827d039613ec1c684db06ef11cc17f403b91620ddc45c8381007610cc1b08471041a070a1bbc36d046613f40e585d91472095c17b841909160834459848d1126029408e8376841b0dec16941cb85b60d941b6839106420c8c45980a701ba0c6c25684b309b505ce45a88b705b600fc1b2836d01be0afc2d985bd0ac614b4422805102e6072c26a820d117205540ba87f7023210cc0b8417385de22cc053817309f613f445c8213848a126c1be84f482e7083c2ed82db06ca0db41c883210ae203720b8c173042605c22b8c2010fed0dce24d803a83f705240aa41ed814e0372084c37303da07fc29b810903322012084c1fb0212145c2b8457983fe096e28b825a8a47106c12bc23306e20b3a0f6c37301a6148c28b81ec831b08dc0c6825683db07fc0f6823b04b5134e16d850e845f0f4c08541ed83fe097c0c6817506ae1f9c11781ed0106164444f88a1104622741b684fd09a615e22c8c7db045e037c0a484d30b2208740ce847509aa201a2c8c22f10f221ec43a836d09fa15e616d839a8a47148c1b9439b82f20e6a1b9c51701a60dcc07885788b0b121c0da457986ae0b9c401457186ae201228ec1f704b50dce370835783fa139a19ec2bf06a20e420c3c55f0a59042628d819504bd034e3b68109043a1e2c06987a1067a1ed40c387af03ee097c12b82370b090cf628e8582830f1db4084821d0f16034c3d087af031a16142c14145830e0972084c0d30f4218f431d87af028a18541ab87b5021214743dc84db09f20cf43cb87b306de12341b9823704b6130c1cc43738efe0dcc2b88336831f08dc0c7825c8ae3106c17287b686af16a43dc84d50b221ec41b280d30f42145c27c8797045a0d5c36781ff04be064c3ae435781a61e8428b84f90f2e1db419784ed09b61dfc239848702921e2c0ce81db04f706bc2b88579004209ec1ab82fe8b53034c3d0823b0a12))) (q (q (ReplayFast.packedGroup 6 0xf3e08a890b07560ecc1ca83b707760f3c2dd83e18d2e05f433743cf822a242c13f83ab07662494490828f124e10041948333079a140c127862f040221d21e6c6990d2a13f434d813786fa0cd208ac9250766056413f8921051e249c2cd8851075610040958905026e245c1ca80cf074a094400d8019097224ac43481bd02290e9634b8625065a0214349439992420a6c499439587320e540ac4399851a0e561ca8398853312140af428d851a2494498828112750a361d2828d053227921d2c89313d50e8e1fc834b00920ac2075c24301d50dd61ba85b2872b099c134839506c10a7e4f1829b14160c8406284b90032283450781ad08d6031a0acc159074503a614f80e887470e8c490828912450e8e14a8283125d056614e8158873f21d43f7891b098a247219ac2690ae10c7602482ac859b0b8c165c2670706015c16642a3884a0b2a0afc26906090566151829113c503e61d483af082d031e1e4801301f2031a016c15902be05744a9802d132d0c2e3f387b685f3053c08342c7887615ba13ac3f9055508be1f184be83cf116c2004167893e0c5207dc5010ae9031e17d83c708f501a61f18451080100e6023875c803312d42578275003200e40978879134100e625784b50037059c1178938803312bc25a84a9003209d417c80c7003600e409c80fa80730be44fb89b3007225540ad806901f7059c4f44069819e281c0998979035a27a407d81e70aa500e64f4806902cd006e25784b50952006413a82f9018e0a7414180c5127228840998139078e0bec01c82a7002606b41fb85430a9228fc2fe847b0746006c0348958818f280c5198a2d018e059c50e40c7826604e44c789c300260fdc2a18a3f143a0f84011801b018e0b1a17cc2d50189079e2c481e6858f25741638a30822b144408a4275896a12bc13a80c5818a28444f48295143909d613f8274854f270c4dd8283136509d61e683e5117108be4f4829d143906fe00781e282cf059c4a582871405059e141829112590356011815d018e15a40bf40c5818a280c1408a2c818b0a2444f40399066263a00ec6530caa07643284019895e12dc4e784b513ba12a44f0801d123e03542d382750022236401c801913ad007646c84af095212dc25a89dd0c02273c4f083cd07ca00744d480c513b6044e15382f8818b04e41e380c513ae0c2c4b18167132606fc2d5859f02260c7415c801313be08bc4b841bf838e275a062c9d7018a0e2c19a40c5878e17442e7859f14ae044c18e80c50572004c4c989df0b5a25c2062c3e114cd007625784b700da276c46c84a913c2273c25a89dd003a277c1d2897100260c742ce80c5025e06fa062c9e1074a25c4009831d0b3a03140dfc993073e275a062c16712c60e2c06281be874b04cc117401d895e12dc03689db11b212a44f089cf078e12d44ee8601088a0ae408985a10b4615ec2fe83f108220e9423d81a9003a25c409983ce803b12bc25484b7096a277430089cf11b200741f8c14f07e225c246cc4b7095e273c25a89dd0506275a45cc2e908010be609c82f89167275c14189ce9143274414189c8913f27dc1418a108887110c4de489d80d626da449c28714110e8600982fb035a0e841fb40f994ca03e243dc9d3138e0a7448c46018c0227821e6c3cd095212bc26c4879933a0a0c4cc4875922e0a0c48c4443888628b2434c929035a245a428c8fd050623fa422c28712ed09663d98258837f0bec0df43a194ca0e82419c97f050625e21cbc19d0c190b7e16f8396904f145c26e4823890e137a406c17d04a9163e28b858a89af144c26b412389aa05242c78498805b00b409147e78fce0a7c14989aa8e4b2034458832f0e492036199832d0e51201e11886368b6303c431c40a9815216c2402c329065a1aba401c36b06da0da43e84801935a243c14389b48fff092410b47f782ce0c523f7c917050a24623f3c9b1050e26e23edc7db0ffe0c8c40047db865a0ca440647b98b2a09523cbc9250f2e25023dbc91312160a1448647b3842206d23c5c78b13f20a1c50947b18f1624943cbc28512611e2e149829f13c91dfe1b2836311751db63b68729065623123b6c32f06461caa352c36506c61a920d0c1a1036a03f42eb475d832e01ca39bc0fd01fe04f22f4c05701450726296855b09310546111837109fe13540be82190292126430a861d0b9607242cc8151035609522e3c23f0b8d14e602b834c837306e41c08a55085610bc11d84f5148e17a20dcc3570fde0d5c40b84f90e6e0d5c2e084ed03721f7c3f581790a7115fe26d857f09b914e63b287f30fbe20243f580df06e20874206841b0a711cde1ab88148b830e0c11c85c08a9f045c2a74733833a0722265c0a5023a024a00fc1f1022e007c26547198fe61fbc0ec87fc8d7f120c26c46bd8d7a1afc04f87d280bb01740b841218242024a371c20101b91b861a5803a8d3f28f40764229829208a234ec09108f11a362f6885e866f08b419b41ef846a07ba31dc219035d027e02d809f001907260a4821d039107060f881c089df14142c541c583b607120e7c23b0a1a13ba0d2c1a5039d18861168337091a023c53642d188320b42309c1fd0a6d0cde1b783368c1f03f407f813e83df145c0f782588c1b023c23c41d183460742110c221044e22b211bc3d5027d051611b814483d707ac12c44d7890a) (ReplayFast.packedGroup 6 0x44034801500e2270414289ae812b01b4007406984fe0eac1d984010022003c036800f0036019c22a80ca803726f414089ae8023003c13f83b30756004400d840103ce00de2268061019500b613180008037006c0074011801e004400dc06d00290046008827f07660eac200822f00d210dc062801b0502000451280130796053c08385470ada094c0c2401b92ee02d44fd4015802a27ac1428a22802b0a2c14089f88023003c13f83b307560054200866500da00442208438802b05d423184370c3e05d413082e908ca147c25c84c7095e1984008801512ee27ec01689eb078a053c0c082d7058e03342b5401587b20a040008a251452276451580130796100c1fb846b03a50046513828113f9003e13f83b307560e5406380a9022a03440088401045e079c21b845d08c2006c00a8095006e003c33080b9050e27ec4fe83c5029e0f64201802d020e150c2a385f10ada107c280817e8173285405ac14f0c99025606380a9022a09fc1d583b30022100422e81e70b720432008c0a9022a0fec008403781a202a4422897c802b034405489af050e26da008c0a9022a02f425784b902b205140688011002a0a1c50d8a19078e11ac01b899b025202544be4037943211ac093855114d600a40d484768053002c1348036802b02a408a84af09720514068800b000e09a44f28a0113fe00a44bb83db132e0054183831112ca02e405a823f149a00de1828088805303440548115095e280425c89ff08d602540a24011853202fc0548115017a12bc25c84fb02b2051409580d1006e04c4008828714362864235809512fa0f6c4cd80170052049a098c0d10152045406382d513ca28044ff846b012a25dc1ed8997037a00543438369061a0d8c071ca5b01c60bf204ac00f07ee0f240d68308806f02fc0548115017a12bc25c8159028a03440db803713fe02540df8976812b02fc1d583db012a06a40874037836e02fc0548115017a12bc25c8159028a03440088287143628640f1897d02620f6c4db899b006e049a04aca01012a265a05ec357003604ac1398503039e0f3409b856302d614e40058007017a18e4048815e84e7006c0ac814504a21a62138c1cf0d32140436041cf8a060cd20b5c6810a061a2a0acc0a902b204520afc0d10152259c1438964825702a408a812b028a056626384c109b5051606880a913a60a1c4e5412b81a202a408a80c704fe0ecc0ac828702be28040a2812b0b36265c4bb8127001e15442a283f713fe12e40b5801a828b03440548159050e0eec1ca83ab07660edc2dd89af028a145c1f0414581a202a40ac8287135e0eec1ca83ab07660edc2dd801b049e10fc34b89fd039e05120afc0a902b20a1c0eb8395022a0344257801902d6057c4d74145876e0ecc0a2416b872a064c1394145828a10d20afc24f04be1a5a0acc0d113ca0e5414c816a81a302a408a839501a200641e7829906490346054829102be21ec068811504fe0eac1d9815908020e5427d828d065a09c4274858f0c5509c61948271079a1ae428081370d810a3627d862d09d209ce128869682bf02a408a827f07560ecc0ac8401072a131c0fe82010036057c138862d06620a6435842718a060ca41e6415f876e0ecc1d583bb0b760ccc3174159815204541ca829907f6196c1968660822b1e2c14882a5053a279a054c0c70152056422e81150f2d05660548437018e0eac0ac89250f2e116c230845307f616e44a18911128a04341e184031206004c0a7840f0bde149c17c41598152031c08a845b09b904561cc8283051e249a063c159051902a6522815f051a0e5408a87b1128202a425c84a9003612144a48381058a031c4a2826b09c61ab20b5c6b104d61aa20afc0a9022a0e54141829b126612a424283cf064902a61ca80a9060e05ac0af832482d705ac17d87b1128202a40af84db095e14144a4848d0d6905ae17d816b02be1a1a0b5c2fb0f6225041ca816b003212740af80c682d70eac1d9827f0f62250420081f112360bec08a8947078e02a4498827304e22524235830f09c2123c2ff860714d605ac23d803d035a24240948902861f24c40548949061e0eac1d9827f0f62250420082fb051a01bc0f884d105aa24441cf83a102be1aca1d0c3b3076e10d44a2843d0a2e057c34986b509d619e217dc27f07560ecc3d8894108020a3416a80a9022a0e5413582fb0d521aac356836909fa006452d89490bb2123451c86850bf619dc0c4839f80b2007a19ac4fd0d350c262a485fd08ed0bee17d850500350bee27d84da815304540af80a90d5e09ac35340a9872a045405487b11282057c134837b062a0cd400c80c704d61aa435584fd0d59031e35986b109fa1ad2054c39504d202a4182832481530454141893504d20c141d583b304fe0454141829b1266100417d83950d661ac4199862b040202a448c8687018e1a4c184839e818f0a0c14d89330a06076400c893708d606f4063890702522142184c283053624cc0ac827f0766166c1d08850822b09fc1d983ab12422494147892708020454184819312150c9640286b7064a1ac21e7c2690b990e7e1bd8269149e0c52184c17504fe0eac1d9892512420a3c49384010c2604564928921051e249c1ca83cf003224ac18483e306660e94492811512160f3c00d8921051e249c263824d073d0f8e13485cd0d6d)) (q (ReplayFast.packedGroup 6 0xdac28082cf007603cc30d864104fa296a014c0290d1d02a609882cb0151036e16b83a3007502a609580a9004a04a2054c0a905ae00ec1d1812a815304ac012811480db01b405480bd89f61372054c06d09f604ac05e8131089e036c34d80e9071a094c12889bd0152269a074c38f00d9036e012812a80db036c09580bd00da19a206dc141025602f435681310d460b5c07480db08ae115409b40e9825603a422889f714220a1c49f40db825602f4351869b0262036c31880f1027d036e095800701b60d620a0c131025602f4079813f8596192209dc12b0832176451c813a81d70154075413b859e089c11884290ce504e618184da826f27dc5088285145d04ae0958135876e0eac20b813389be12ec26e4131858a2912095c3b70766049c21a812b0bda004400a82e3055a0aac0248129031a131c276412f8a2e13e2095c5ed000e00ea094c12906be1892094c0f50b61049e05e83b70756141405c41158d2203cc31f4113847615e2088c5050ac503a60748471050a0a4c49140e993c603a4505410d84de1772019c5f30065042e1a280070d1e041e0cc852e81f70d9434840bd85d2099c1c082a28067162c04440258a36136c239818f0332174c12f83a70066087c11a81d70366130c00380250cda19d435186830cf618f410e814909aa067406f8490802b005405e869681ab121c28b84da81a317cc20b8822802b182c00a403589b600d426f4015802a19f41258645010616a4316401583520eac068810f002a069c3304015876e0eac20b84dd09be12ec25c80150cc103461db83ab001602242c58a59006b144c20b4015802a00d435040cd83321492063c417104d031628481b8817b031428b80c7017a06e2063c537032a1982062c1fd0cc102f63308517032607d412f40b9882e137205ac90f12160ae448a40a98986136a04ac26f057901b617583fc80d312d40a0403d85c60ab201bc36b01f500d602582b0805b294c1c8402585d609d200dc00704ea1a3a00cc2eb0639004600382df001f00ec1338269006d001e04a8011000e0064141829b052a282a003c0150022003c00d8283052a001c099802d027204ec02388a1019e189412f84fb053d001e0088015001e09fc1d983ab000e009200dc0150022003c13f83b30756001c00d8025809a100405f82ed074a008e0cc85308037003c023801b001e04ec4e389e3002a00441c580cf0c5a179c312401b8022006c144800f004604ec45080c50022003c023839d071a033c31640238036004400a800f04fe0ecc1d58007009a100401a80bf073a0e940cc825e8037004400a800f04fe001c00d8023009a02fc290851f0749008e0088289003611644f7845113e210dc13f800f004a26b400a8133025e00b44ca814f01a9006e008828904fe003c26388a1002a0ecc1d58401097204cc09784af13e600b44ca89f5035a008c01e4015802a004403482890036025400c827f001e131c4508025049a26b2034c095003609fc00780150022006401289ab098e09344e3401b8036004414a829b05060054007827f004a01c4505402587660eac012401b80220a0c14a800f003601b412689b48037004414a829b0506005404a8a0b098e274200ac011001e005400d8071006a02a4034828304a202d2054c01b002200d405488b280d30944034401b8022003c00d8135027602e405e82830536094c4dc40bd817a0a3c12989aa817b094c4d8401b8022003c00d88b3049a0a9c09c80b981720a0c1478a04817327a414d8a1e815300540078071049a0a9a00dc0150022003c1d983ab04a2006c08980a9016b094c4d240a987560ecc00d8113050601a612989a28037006c141828f1399006e4ea829b138d0056008800f018a0054141829b052a282c00d8139027626d412789d08037004400a8283052a031401a825113a100560628011001e006c01a8251002900d6003800f04fe00d200dc019027204ec00a824f13560a244d640198032279c15089e280330a3c14489ec802b228414489c68023006404a801500220fec00c800f0022025400a812f00d2265c01189eb027602a4099802d0272006c05a80b9018a111c34c80c7095202f450040c793fe09640d6867e817b1a640de868b046a07aa05cc4b9095e27fc50081ad007b00f40de84f703c102d600780110032025400a813b015204e4126801a80d3006404a828100d2289405a83b70756105a05ac019012a00441fd801480d3006404a800f002200540978281133e008c09d80a9026600b409c801b029e01a42a18a3f007a28ac1fd84af088619c2054c9cb05022762034c14f0b5d00de1bc836080531a4413586928033004400789e50032266c097806880332794008800f0032274c09d80688033075c00c843713ca02a44be83cb00260444008800f032e26dc09f8029143a093c05a856b0a8a0be450a845b006d02d60c1815b00c2255a014c43708a2116450b8a1502ba053c1f582f880332794054897d00260044007809514120a5c5098139027626dc4e98047049a00a42238a1d003212e450d8a19037a06b41fb858703c100a64e989b7049a1a641ab84b900521ecc51b40a993ca0044007813300d301a450940118756042c0078011113a09fc1d583b3002202a4509840112fa003c04a864d029e00dc50a40a9802227940078069852e01b45044011801e) (ReplayFast.packedGroup 6 0x132426d41018332117a07fc19904b903f615d812905f901e604f80ad06c201e40e140e980f6016a06dc07b000d034610d880c817b102c05e40b981f21372056c3d10143101c0044005800a048a00cc005003101160028044813f001408a4071800a02b2033c00501d1016e002809e809f001406d4049800a016a019c00501a100a6002804e804b0014024401d800a00ca00dc0050051005e0028024801b001400d4009800a005a003c00d000b007400480070009002600380090302053c1008106803b04d4003801d02be019a00ec057003a056c32a401d869a199c26a865f000e0ed407f83bd01ea01c411386230202040c05080a30c96193c32984a70cba05dc24680ed129e23e44c8861d02c228ea003c00709f6007426e40718cbe1404333401d800e0ee41d68417032e06642ab865f0caa1404333850b00cd001e00e80070171019e32a863301e6197a00ec00702fe001c033801d09be01c432a819b0bda0572038c0ff01fa12f4301406787720eb420b401d87720ed4523816900ce01c406540078332065c0c881750c9e192c32a82230436062c0d0859304aa075c2e38007003906860c581970332195451c8513094a199c0d0865301da19742f482e70c4603d432f41a18b8e062e17480630316115c065418b832e066432a863301e60b9432f413f832204fc214837b00b20bc419d81710fee14d20b3c2f106760dec0b3413f88520fec0c58185027e12cc0cac2e908cd017608c805c827f061424f849503160fec307813e830b0bc419d85cc8307119c2028468830312140b940e3847a038a0b6c1db072d058e11e816c825713f409541398a0e04e20b0c16302c1008626a802082a3037c0a8416f843a08a2071c16f01c505b60c4854e821708d42e940198476142400c810a8207020c0b64007820603f42c2400582fe001432a80b907720eb420b800709bd00160c18181030a0404002815d8c6603cc0ae418587720ed421a8185075a001433186670836192c20b8659081a27120c2c0050c9d060e002866302fa192a0c0c505017105fe28b80b882bb04d432f40b987720eb405c415983b2067431d403583d206d2002c1590009001e25c84bd0c1d0016002803503f2121c003403582ba0ee41d6803482bb00242428088820303fc080824302b905b610c821b0cd505ae26a8149083600820afc15f020603f40fb858482bf00242aa858f0111057602a816c82b708e452341598402011c39b4141891a05020a7c3fb0c1d051618a83170916022c29d4141833a071209fc02909ad04e620984dc824f0aec1aa82fc813304d4455812711361a2409c879d01ea1c8404c813b80ae0d7209cc1351156049c079889a826f05dc52e41358a2a0b9a098c36704d60b02093c5170b821e74098872101e2049a098c1ff09ce1fd200cc01909e9049e17388aa82470e0c015801a822b126c23f811506fa13c208ac42f0856005a022c0450019043e13685cc815b0ebc0f4819f07620ea4056401987d213742028018800f001c0d040e9800e175a04fc007013d0266003809881c7001c21840db800e10b202dc00700b503460038276815f001c1f340ad800e1282027c007092d012600380ac8067001c0574029800e1202012c0070409006e00386108033001c2364017800e0efa00ac37d0b69003e00b83de801b001c006400b8eda231c46683270e59001e01980150c16003c07980190c86002c0038049068200f2003c0150c16003c07980190c86002c01d8343000d006600c800f002a03cc30581270c92009400581150756020c31a810f05d2048c02c806100c618dc06d800f02ee006c0008801137e26b44da890f002610745304019802a003c079860b024e192428080d10c820c8c1b486a50036191c02783910bb228e4098805901960b8c01d8135000d003e005800f0092004617180a8801f049c012868f000e0c84007800b06920d0c1a280150d2a1a4c07482ef06c61a4401482d701c5003e0128011001e1a3a008c00b004a04dc0088019002a1a6409381ce826f0d2c005400f804a034434984fb04fe001c190800f002a049c13883630866136c3488029081611cc16b82bd060204a62e185b681a30214005400f8692002e007800b01a20222075c37f01d5003e00780070272003c00385130269003e012800f002a04a4166813681a30edc1d580d0826f009434780f50c4d003e0088347001d04c632484990c6d04ae1b584988247006c17480ca8217142452a40c78a2e16e2012c3b70756009406340fb8462048a074c36b06d21aea054c34b055901b6206839a809f18fc16d86468067006c1ba80110726291200dc01b002a0b9c00d80150a3e04aa00dc12b009e006c27d800b0065006e02781310256009407480fb003602a4036836b02760e42074c12b015201b420c800b01d2041e2f9808881d30dac11382cf0c3609f407a862906ca0e441908298809f01b40278501027e0214352404f82620b2c09580a900da1064085804f01f604fc27d81410466041c1d1803901d1041e27d810681f7009407d410b826202a409581370216256c09f851b01f5042e4a884fb0746042c083802880370c8400d4141820e18e209fc131059604ac21480a900da0dac20c81410c3609f41c8813f064200620a0c257100e0b3a09fc39100760c84003413785922912074c0850cae)))) (q (q (ReplayFast.packedGroup 6 0xe07a800280ab015416141458be6121c0a28822829f015c06541458a9607a42048a4b042904fe53981d101110436246831280070d940188003027e05140ab88d111ae0cac16d83910bb61774107852b021a0e0c02b85ed109e20c420681d30832053c15f410d800604fc08681458b8200c42be880306ca051416d816106560e442ed85cb047603c43bb840d029205e40aa821d01aa1e4a0b0c0f10fa1051607887d6827f000c1b2803106d605140b38169030a0b6c0b0832b0722176451c812b01da04fa0b0c16105b604ac20d86190a56074c41641858132233c076848d02da023c30b88710a52021c2fc88c882d30dac1b2816905b6061419580f107221e5405985d882cf051400180310b8e0dac1b2816905b6061419580f10722176451c812b0efa01643ad801f8312045c0b3801e827b062408e80410279061607887a682d303c43d54145800603c409785c106d60d94018816905b6061419583910bb228e40958144830b00c40b481850afa1e0a0c2c2db0256106c30c852b03a61dca0b4c0990f9e03b4246816d011e185c0df8529010e035c3e4414581da15f43bd413f8bda2102001c12d000603c408581970eb5042e1748513003a0fcc081c42108cd000e07880310332148408583a704be0d5c00187630656040c4b4808f0eb104b609d85130be6162c539411f848a1e92067c053019d043607887ac80db0664085403180620974036822f0e4d01b607a806c8213086c10c881e80db0974018806d01e203ac3d1409785ba22ba03ac0750a0613f439840758ea21404397403180da17b4036803100ea097436680970a02140c36d812d0db1025e04b803100ea0974366806d0db60dac11381eb0db20b6c362840d02fa143c20c81f50d9e0284369826b021a05a203ac03100da03cc133807509f6042439784fd04261cc2084c4fb09da01b203ac06d06e6099c079803100da09740fe87310e5e1bbc206805901421ca408483210e4a09341718a73055a010c033402785c609341568075004d04261b683650722090c2ed861b041e095c15e841904d607d401d40cf808601ca04bc37300d900c6036803109f6084c018825d04ce00ca026c195003900ce0788260806303d401880f104ba01b43ca8033009a1eac1b982db06ca1eb428c839106420cbc06787a505e2021c3c4819d06f60512026c03304ba03c41b2806d025a1464026811f072100ce018825d01e21e5403685d90bb628e4107809706e61eac16d806d0f5a146411682f7059e122c20c81f5030a1e843d2826b00661daa04bc5db0ae61e542f981730ed61e2423981db035d013603682d704b21e82018c0f5009a03c412e836500da04243d582db012e14641c88333065e1e843d2800d00a2047405880430061047e197813e809b03d4026410f83220074289842307e6047c0b8806508cd01362ed820f01e20974036804d05b6128c3b5840d057a06143d2826b00b200ec19f810e809b03c412e806d009a1eaa134c051000d012e0f88189022e012c1ff426780da098e0c8801d0a26065621183f30329098613085010a061f5a130c7ab09fa1eb209fc13f0f490426036804d8322016421482e900e607d408480d30099043e171810e835f067410e81ae83eb01640fa425d8afa01b212cc059085207d2129c40d04a30b6c12185610a59090e1b2827d04f20cf2036c24300d9093e11884d50e6505fe0c0817e849b0b8c2fb421184220f72121c517024508ee0788786840b1f0416e87ae80db081403680f5045f03cc05286d0828308b40a0401b8a0e006a038c23d00e1051611681448283023c0a041078302041a04fc505013d01b6102806d05b603d407981eb014a1b62112c223044e08943c3420583d601b40fe80a501e20812114c1fd01e214e4102c7a305b61eaa0fec72705b61cba04fc483013d07d617180ca83db0d941b1873883c305dc37b41d3881a074a036c06d01ea03cc05286d10d8e1b140f086db06d6079c36c81eb8a26048a0f3c40d09d507862828122826f086c09b406d814a01b4078877d0f46079c091876b0a0a144c28c81e10f5901b605287270dfe1b341b681e702461bbc28285130e6201b439741e789f6048e1bd80a109ba136c2c1808914e60f4417a8565056e048c18f402586fe01fc024802483c301b43d541d382f211220e7c8c109fa230a0e2c4b309920c6a0e1c4b309920c620dfc71301e21e420dec0a70bed06de18f84b1062d025e2828096836706cc39181d90e2906ce0ee81df10cd0276053809c82ff0d8c0bf40a1867602820d0c36306ca1eea0cdc4ad09b5062e1a085e482ff0d944704045800e0d0c2f284b3008905a616b8a5a825b109c096409d813a001a022c341000e01140f6402d82560b6c016416789160b440b8414d902213f440941398e960cbc476407780ee053205dc3d50672137a019c40d0579006e05d83530272124c019801b0d7d043608682bc82c317b4425415d82ba233c27e88d080f313bc03c415f8c1213bc044415d8a06140447a415b87f6133a0a7c2b505a504a611d850d0a39038e20c80e2820308e40804123893e125400441158a2e06e203cc3810a0a136c26e835308fe120c03c40a194b20bc40c2816707da122424a80a081cf0b5406940a586fe015c012c02501cd00661c080188137026c0528006800b08fc00241038986) (q (ReplayFast.packedGroup 6 0x104c20a801d03e600a40904007800e003c01080e90f7d008600388bf11d2003c06f802111d613fc1b88083106a22040848041114e067407d8857020e2022020c08301b602ec0348808804302dc0038835117e003c42b8111114e141404184dd09b601fc440400780421ff401080af001e001c083884c800f001c07487a8800f20bc469840d01be20bc4698179029208c426a808300f6001c43780bb043a01a423e8474804302bc00780210081014e113869e8083205402980410bda1d92020c053010601ec003803f00a2016c38c87f300ba014403982d50192033c02040c982fa1f7a020c7df01c213fc113840d01a2165c29580410895017603784ff00ba20840ce869d106e0d0c0de405d89fe089c06885931472095c20c80d280b701ec003803f03e6132c04984ab0962136a029c05300f6016c3b2405386e2038427f8227010601ec003805d007e086402980930e3203dc2c98a390a461faa049c1f301360372029c1330696102c01d82d909d61faa010c00f015e0084083800e808300ec1f7830a80430104041807b000e02ec03486bd00f6020c029805b09fe089c3c287750f1e05ec20d821b02920764010859301ed014e02d879a80831384070804109f6020c03d84dd09b6024c1e0846f0ffd010606f82270082217441c821b02ee020c44680931156093c0ec87b880830dc4113808300f6001c049804100ba08640ce81d901ee1a742c98a390a46095c0e6885b0832122c02980a701910176410805d107d0106412884300822192083c0830176031406d4093810602ec06d80698402011c04d811b01ba01a404940af815e01e446a40f781a209540bd881a819f0b8c06740af815e01e447b40af815e003c05b808301b602ec40b80c5807e072a057c00f00f2217c41d8085081a036c47881fb007e158413c809f0022237204fc2d90bc101fe205847303f6082c0ac40158936005404f8343099a049426c402f805e14b2007c135001d0176206821b0391013602681e10e5d01360bd81790ddd01062068150805f164409b400f805e003c28d83570dc900be0178041001e064402640418a26003a017c00f0a26006c017812d04921374083841300ed00be174811f015e1b92007c02f0afa1bd4383802f00821d3c017810d06e200bc00784fb01aa06e2007c2310e9a106c017824b01ee0754299853d14ae14fc0bc81490e7a103424c839b0392185430c82d9043a172c2b387350e22054c0b2807f00ce071c00781bb00862482020c129018900be3a6815f02d21d3c396873d0dea10342f680590dae089c27f81470e3e05cc098882300ce01042fa80d10b2628e412b80ed08321d1c0b8835b06f600bc0db8582808307e402e8119008204940a1413186e21cb4206822709fe1c440ec819d01a21a742c985950e8e28e4107837b014215d43a0808914e6122c2b285d5056a04c40c3414786e213fc10d817d0dca007e02c801f02c618540a383f482e706243724169816e057e39686f504361d340be873d0e0e05240b48a3902be1d3c27f841b0a46008436b85c70e3d05a6396821b0e9a10342ac852c82bf1bd4396874d0e7a1034383821b0c12141426e84db0e22057c1e084730a5a15342ae824104ca056438f41618dfa12343824117847a045c0f88029034904362e086d68057091c1c2802b00cd04060668539019a000c07a80f100321e8a066c003019a040407a88c28203000c06680f10b821f0a066c0cd000600c41b58101021a058407a88bd112a0cac0b680ff10d60bbc04388ba82c3000c08080f501e2171c3d1410d8a02073a080c5c1019a000c018812f021a040427e80f10f8104061b5800301e20402086c0f10f7904063cc80ed02da023c24686170f1a14a404385f90f750336080817f01990406066838902e503fe076808f021903360018101030613ec00180310a0203c426d816908e603342c1818101fe21ac45d8167048a061444a40cd8006060c28080f1006205a406681610f4506160a082a90b91060e0018173020303d407888c302021f0a0b9c5f302e5033606687a282e700c400180f501e205a40b98167020222540b6886a82e703c407a80030f461e340cc816d0ba608d43cc41698f7a040445e400381ea000c27d80330b06162c0adca73027500ce0ad800309f60d94018803309ba136c23983d1003203c43d3876b082e1014304858b09e61e243d28795043a09140ed819d0a8100ce0ad800302d200cc00184fb01e20d5c3b441698006056c0198003006205a41b284fd09f6136c23980f101aa163c3c887c9048a16fc0f284f9028205ca0b4c0f102d105ce3ce84fd0f3d05a63e784fd0fa1056e00d812d02b5059e00e83af047e015403b810681ff08e407f415b8be6056c00184fb06ca00c407887a70f5a1e240b9818108e61e9412285bf03ca05043ca82e9015e1d6a0adc00306ca00c40ad80cd02c313ec27c818f01e20cac0cc80ff06ae097c10f81d70b1e05cc23987690eae1d4c3aa87590ec2135410e819d029209ea0adc4fb06ae03c43b1415785d202be1fd819703e2119c2348183082a00a4267847f015e08da08fc4870b7207a40cf841508260f74014815a818f0844063400381ea000c29c8161006203c43d3832b06d2000c1b2815704520e442ed80d9023d058600c8002823f14142c584db08e603c408f41578036) (ReplayFast.packedGroup 6 0xc8c17f82fd08e6137c205815502a6082400980d1035a078c076879280ef06740ec847880eb22f442a802301f62392019c2190065017e10e8250805305240bb821903b200a409b81590b2a11cc2e585eb09bd014e43180ed111100ce0ec8052801300241b18365010604040438738801317cc0418031020206a400b803300ea1b6436a86d105b60da404380650722176451c80090c12017a03ac083035217b400b407385ae0812019c60901e603c407081a901aa020c04380170e4e1cc40188729001200cc38b8071812200d2027c37b009e0832036c7c906461f3a033c6db0a021b3201bc0370271019636983230da90186119822b0e45002624384df047a067c0f481b502960f4c03881e9033e121c00485bc8087010c3984017802e000c06a81010be6182403a8055044603cc36886d90db600ac362405f8d9603b436d40558e4e0154398403380661caa02bc1010e750146080872a80730b6c04b40178006005c3bc80f3107a002c3f240178106000c00b877901e21bea00bc0d50006040436380f30dfd000e00b80390006020c0284003802e00e400140518b8220f2001c5c10dfe000c42340398a72170401c8051002e21c4439805f103a08c4015886a807301840118051002e018402b82e900721fb2030c5c100a2005c066870c80bf21c427e887280a314e4041805080bb13f4015c1790055016e19183291161014600b85c10202014408087270e6217cc02ac6ef04621cbc026802a80a317cc03a404381da1c5a01bc32b06461d1200bc0e9006e005c07a86fa806f03a429c8223002e033438a870f0a021bac0bb802b025a1c4a015c36b0836103426940178086020c00b802b019a1c04382870b010e0d941b4850100a217cc38482db0722176451c80370b8e058200bc01700610146028832b065e2162028c70306461c12021c5390106092c02185f30093033403a4043808617cc08080310e7e1be43a8874b0436021c206874506460942021c5f306d6121c0808031028a137c2058043043607240fd8749013202cc2ac404386d61bc437b82db09d500d624680ed09ca035a013c2eb0565005e051807d0091001e00385130b06005a012c1b107ad005e00b8007004602fc02d4017802e001c00fc51b0332097c26d801d0982007a00bc00704c6001c09680070866104c0c080170036092403b8088802f001c0368025002e1ff2012c017000e059c00780ef0ec9007e1748102802f001c2898156800f005c003801f11a6009c003801f0016234a00bc007003e04544694007804a001c00b802783ee096c24380c6804b04540034017800e002e28b8356800f002c05f80068017002c2f6801f006a21bc0138899002e002c3968043004a2332021c13b01162354426841b06de123419b86170a5217e404388c6806b002c2f6801f004e22640ce872d03b6005c46a800b109a106c31080a51199009e2e3800a802f14e4005c01f105e1ea445f840d00f223541b880171132009c04380671046231c07c858309f6002c01a84fb00a2106412b8615041e027c45a833f008600f2028c37b00a20d6c06981b700de177a01ac8d506e210344268a6f01ce0e6a005c8c70e5a233400582ef01fd009e3968899011a23541b8886f004e2334050872d10de009c466808914e60bd41bd81b70245009e246814102da160427d85a50b1617e44634017804e08f402a819f1046052c07c8417002e0f4c01a4055803e02ec0138055001a1ff40f8813c80ab022453981a303821ff2013c01f0f5201e446a8371105e22fc206884d004e21bc0cf88230782085c0bc81e9090e160c3d984fb020a148c2ad8152804f2354206872d043a14b40e4855d09f6170c2c584db0246231c23988cd06ce0912004c1170011007e013801f11d1013e1b082f3009d009e00f883500f205f410d8055003e23ac27f8227004e1efc2e388a703ba014c06888e30b2603ac0b5885680ab092c003401f803e20e410d824b000e02fc01387d300aa22ac0ee805d09f6136c2c1858b08e62234539815900be00a442e405d803e015445580270fa614e447b824b000e0294479848d02da023c1b780ed111a185c04385290bf223ba02ac01f004e171c3e94027849603bc003401f803e092c0038027107613fc02a882503ba03bc3ba80610bda089c27f881b01ee28d402e406183ba080c10c860d1042009441b405d89fe17ec052883680ab007c125800701de171c3ba40278496001c29c80ef0ee9007e00f8079081a092c003802700aa17b405284ff02fa086c02e884310b60774029405d89fe086c01781c903ba0dbc4544055881a22b40ee868d043600bc01484fb09b6160c2398159111d009e03c801f044205f4206821b0496001c05f80ef0f361f540ee84ff04aa00bc02985950f0a1f3402c820f01421f1c04f87b5067e009a00fc17d081a092c00380bf003e08fc002814500aa0224055854d01ca0f04031806100ca02d40608960803f01e4206824b000e02fc00f80ef0faa13fc09180a106f601740cf848703d2019c17080b10236030a02ec4a3017e02243c78a7305ea077c0e1802f027e08f43c2401f80f205f4206821b0496001c07787d50f9a13fc1b781c90f0a007c3b2402f843600ba02dc00f000e0106174801d0b1a036a014c14902ee15dc2b9855f0b2a055405e81368043026c06d851309ba))) (q (q (ReplayFast.packedGroup 6 0x7c004c00901e6010400d80210216065c36f400980360084020802b00cd001617782ff0076171413580948007232427e88ca8003001400c80050afa00240028003000200c4005800d001e145c2c7835700261cfc38d80710e71004e0098061002e1374205801d0e2a1d4437c803700bd007600e805d0db9007639080710e85004e38586fd00e21c0a007c0010006002c0068061001200c438280230e961d2402e86f2801b04bc0024009803e001603c800301e6000400580350e621c9c002800d00121ca4038807f0e2e081c02586de801b062436f400980060e1c0008081001a03cc005872700121cbc377840d0e620b6c0028035019e061c19482430c36010c071825680130014000800b000603cc3988001000603cc01a800b021e144c2c5871700e21ca2002c0010016000c07986ff00aa000400180f300161c9c289858b02160074394806b00fe0abc1034003801600040098003032617043614003800617b400980030312002c00086c28007002400080310016000c00280290a721b4436680650d8e1b6410c8044800b000400580090062001400780330da2019436386db100600b2002c0010016000c0048047000a1b4436286c70db61b64112805c801300040058013032e060436180010012056a009c0010062002c017800f0026170436886d500ca0da401e826309da1b6416d83910bb228e40f786cb01da143436d403d8002002c01885c10daa0da403286d1001e1b1c08586d905b60e442ec8019147204ac36d40138002002c017800f006200f436886d50d9a1b4c0328369009a098c36c82db07220024362807900250136000800b0062019436686d100061b1c10c810b0db2011612986c4805b00b436c403d8bda00bc019c001002e056a017c58f007a06040008031001617b436886d50db21b341b482db005e1b140be840d010e1b2411380330a1e1b2c02c841902e20474006403d8b1e00a6000800b00521b1c0c086d90da21b3411186c500ba00be27786da8053000400580030302170429c80058002011c0028031001600bc38286f300521c72017c001008e001400b803100160da452c840b01f229bc017813b029e022c16a803d008a1c2437e817d006500be3a8870b0df206cc01740478016015437f4045809a13ac0198720807b1be437986ef00ee1bb2001c01700061b2201cc03911820b5c45b4027813a009a01ac03100a100ae074812c804700c402b400f83da003a00bc1a9002d008605f80cc801702fc08040018042163c000802300410006000802b06da00840ff818d0226145c26e85790aaa002c205821f02ea1f843f187d90fba106c269402b81060006000802103fe0c842aa800b01b601ac03780dd014e0ab43ed40018042000406d803f014e009e0ff860480030084011800901d2008400080270032200c015803d006a002c408403580420064005812f013202444078035103100f610e8365081a0b6c12983910bb6083c06c82bf06aa07fc28b800b031a136c1bb87e880570064015888b110e22440978071013100ae06d801906ca103416d82430722186c2ed820f057e0d54015888500fe004443b402b8722176c06c8517025e136c1bb8052804f009c015800b0ecd00ae10e825303fe002c0c68754804f002c3ab40018042008c01380e90012008400c88030176000406f812f007a00ac46f88e1114607fc0b7818d10a500f610e824b114a239c0ff819d031a01d2015c0210032002c40580710fe1000606d803f100607fc2aa85170016063403780730001009e0048021003203a409788610f1a21f443f80711105000610e800111f6276c0d587670ed203ec3aa4021804200f40748829010a01f44154021810a01a401e80e901b600fc0108343013a011c06e80450135008606d803f010a01a401e80e900da00ac00e802107e6225c0138088805701b404680db007e021400480bb00d200f407480970056023a04bc8c9113601fc3708092805708cc0158011007601fc04b406d81b600fc0428009017601a401e80e900da00740d383f3004e026e01d807f0ff501b604680db010a002405d8069007a03a4036808f80f2023a036c09b00da231204dc0df00e221b4464816f012f212406287fa811f01b4465408d81b60214034803d01d201b43d24069807a021400480bb00d222540468343013a011c3fc408d807a22ec04688bc80d3036c03487f8811b03a401e87a300e201e4461403d81e600f2044c07f007500f601e808381d21dbc042877100fb036c036c07f0076004601f8010808f011c371403d81e6036c01f803d010a01b4074807c80ff0d9416b826b065a01fc2ed839106a20d3c07e407f841e0364093407d813a0d0c06e804504020d0c01d876104d60cb40e28a02808b01ec0c58045033501b607980e9007a036c01f80a706860374100875e807b01e4020808501e603a40d08803001202ec06d803f00da01cc1c8803d0f8a0ca4008803a80e70b540548073007500f61c88a5b064200f401d406d81b603cc2ec8a3900da1f2c3e4812b0f0203143b0406d8bb603642ec8a3901e6036c01f81a100fa1f043eb806d0f9e03b4177879d05fa026c0f9826b0dc2037203ec0db007e03cc03e82d505ba02a401d407d81b6200c05f80130f7a1f440f38783018a1d8a009c17d0bc616642ed80d90b96176451c821b05de) (ReplayFast.packedGroup 2 0x13a007c00d0062003427d8014801b0024001807902b900162f484db09ba0924012400389f6002c0018019004200141ab86e709fa1ba2002c4fb0016000c2bf852f00c601bc06540038016000c03c80488007002c27d84dd0816136c239808501b601e4074801104c203cc0e780030efe00e402d80048017)) (q (ReplayFast.packedGroup 1 0x9a001c0050006002400584fb06ae0532004c019000b002400780490012003c006834309f6136c26e80b9090611fc056807b01b600fc049800504d2) (ReplayFast.packedGroup 0 0x135000e00040018031000a000c27d852f00d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15769 : (runProg 6 (evenMask 217) (s15769,get4 s15769 0) p15769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h72 h78 h80 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s15769 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5376 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u124 Z1459 124),(R Z7752 u98 98),(R u124 Z1459 124),(R u124 Z1459 124)⟩,Z2677,Z3854⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R Z5620 u102 102),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,Z1819,(R u126 Z2979 126),Z4472⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6798,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2162 u10 10),Z3274,(R Z4970 u102 102)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z7539,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u109 (R u103 Z2422 103) 109),Z3578,Z5228⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5438 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1554 29),(R Z7795 u99 99),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u103 Z2819 103),Z4056⟩,⟨⟨Z544,Z5671,Z544,Z544⟩,Z1835,(R u124 Z3034 124),Z4572⟩,⟨⟨Z982,(R (R Z6839 u98 98) u99 99),Z982,Z982⟩,Z2242,(R u124 Z3308 124),Z4998⟩,⟨⟨(R u93 Z1286 93),Z7617,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2492 49),Z3635,Z5258⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5521,(R u72 Z173 72),(R u72 Z173 72)⟩,(R u93 Z1592 93),Z2850,Z4228⟩,⟨⟨(R u16 Z570 16),(R Z5721 u102 102),(R u16 Z570 16),(R u16 Z570 16)⟩,(R Z1949 u6 6),(R u124 Z3093 124),Z4720⟩,⟨⟨Z1039,Z6863,Z1039,Z1039⟩,Z2277,Z3471,Z5037⟩,⟨⟨Z1375,Z7667,Z1375,Z1375⟩,(R u49 Z2525 49),Z3708,(R Z5281 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R Z5589 u102 102),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,Z1659,Z2885,(R Z4296 u20 20)⟩,⟨⟨Z724,(R Z5801 u102 102),Z724,Z724⟩,(R u103 Z2062 103),Z3211,(R Z4942 u20 20)⟩,⟨⟨Z1160,Z7338,Z1160,Z1160⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3533,(R Z5201 u20 20)⟩,⟨⟨(R (R Z1435 u20 20) u60 60),Z7731,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u49 Z2591 49),Z3763,(R (R Z5323 u20 20) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5385 u20 20) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1474 29),(R Z7769 u99 99),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2714 113),Z3861⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5637,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,Z1823,(R u126 Z2990 126),Z4498⟩,⟨⟨(R Z907 u20 20),Z6811,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2197,(R u126 Z3294 126),Z4975⟩,⟨⟨(R u72 Z1233 72),Z7543,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u16 Z2451 16),Z3585,Z5236⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5455 u86 86) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1564 29),Z7800,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u103 Z2823 103),(R Z4088 u102 102)⟩,⟨⟨Z548,Z5693,Z548,Z548⟩,Z1864,(R u124 Z3080 124),(R Z4604 u102 102)⟩,⟨⟨Z1019,(R Z6845 u98 98),Z1019,Z1019⟩,Z2247,Z3333,Z5005⟩,⟨⟨Z1307,Z7642,Z1307,Z1307⟩,(R u113 Z2506 113),Z3642,Z5263⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5535,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1604,Z2864,Z4252⟩,⟨⟨Z575,Z5734,Z575,Z575⟩,(R u103 Z2023 103),(R u124 Z3097 124),Z4924⟩,⟨⟨(R u29 Z1044 29),Z6867,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u124 Z2287 124),Z3493,Z5043⟩,⟨⟨Z1395,(R Z7689 u98 98),Z1395,Z1395⟩,(R u49 Z2531 49),Z3715,Z5294⟩⟩,⟨⟨⟨(R u72 Z386 72),Z5598,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u113 (R u65 Z1705 65) 113),Z2892,(R Z4312 u20 20)⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5807 u102 102),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R u103 (R u72 Z2066 72) 103),Z3234,(R Z4951 u20 20)⟩,⟨⟨Z1183,Z7382,Z1183,Z1183⟩,(R u45 Z2383 45),Z3545,(R Z5207 u20 20)⟩,⟨⟨(R u124 Z1443 124),(R (R Z7740 u98 98) u99 99),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2612 113),Z3799,(R Z5333 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5404 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1489 93),(R Z7775 u99 99),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2757,Z3880⟩,⟨⟨Z531,Z5649,Z531,Z531⟩,Z1827,(R Z3023 u60 60),(R Z4520 u102 102)⟩,⟨⟨Z936,Z6822,Z936,Z936⟩,Z2209,Z3300,Z4986⟩,⟨⟨(R u72 Z1237 72),Z7576,(R u72 Z1237 72),(R u72 Z1237 72)⟩,Z2456,Z3613,Z5243⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z5463 u86 86),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u29 Z1568 29),Z7829,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u103 Z2832 103),Z4120⟩,⟨⟨Z558,Z5710,Z558,Z558⟩,(R (R Z1868 u98 98) u99 99),(R u124 Z3084 124),Z4656⟩,⟨⟨Z1028,(R Z6849 u99 99),Z1028,Z1028⟩,Z2257,Z3352,Z5011⟩,⟨⟨(R u74 Z1343 74),(R Z7646 u98 98),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u113 Z2512 113),Z3651,Z5270⟩⟩,⟨⟨⟨(R u72 Z332 72),Z5546,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u16 Z1625 16),Z2871,(R Z4262 u20 20)⟩,⟨⟨Z585,Z5742,Z585,Z585⟩,(R u103 (R Z2028 u99 99) 103),(R u124 Z3101 124),(R Z4928 u102 102)⟩,⟨⟨Z1117,(R Z7129 u98 98),Z1117,Z1117⟩,(R u45 Z2303 45),Z3500,Z5053⟩,⟨⟨Z1409,(R Z7697 u99 99),Z1409,Z1409⟩,(R u113 Z2553 113),Z3726,Z5302⟩⟩,⟨⟨⟨(R u72 Z398 72),Z5604,(R u72 Z398 72),(R u72 Z398 72)⟩,Z1773,(R u113 Z2933 113),(R Z4356 u86 86)⟩,⟨⟨(R u16 Z784 16),Z5846,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u109 Z2110 109),(R Z3258 u125 125),(R (R Z4957 u86 86) u102 102)⟩,⟨⟨Z1197,Z7521,Z1197,Z1197⟩,(R u45 Z2398 45),Z3563,(R Z5215 u86 86)⟩,⟨⟨(R u124 Z1448 124),(R Z7744 u98 98),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R (R Z2652 u20 20) u60 60),Z3818,(R (R Z5354 u20 20) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5414 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1501 29),(R Z7779 u99 99),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2787,Z3884⟩,⟨⟨Z539,Z5658,Z539,Z539⟩,Z1831,(R u124 Z3030 124),Z4540⟩,⟨⟨Z968,(R Z6830 u99 99),Z968,Z968⟩,Z2238,(R u126 Z3304 126),Z4992⟩,⟨⟨(R u72 Z1247 72),(R Z7596 u98 98),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R (R Z2484 u80 80) u110 110),Z3619,(R Z5249 u102 102)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5499 u86 86),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u93 Z1582 93),Z2841,Z4212⟩,⟨⟨Z562,Z5716,Z562,Z562⟩,Z1936,(R u124 Z3089 124),Z4680⟩,⟨⟨Z1034,(R Z6855 u99 99),Z1034,Z1034⟩,(R Z2268 u60 60),Z3427,(R Z5022 u102 102)⟩,⟨⟨Z1362,(R Z7654 u99 99),Z1362,Z1362⟩,(R u113 Z2517 113),Z3675,Z5276⟩⟩,⟨⟨⟨(R u103 (R u72 Z336 72) 103),Z5566,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,(R Z1654 u94 94),Z2877,(R (R Z4278 u20 20) u102 102)⟩,⟨⟨(R u74 Z606 74),(R Z5756 u102 102),(R u74 Z606 74),(R u74 Z606 74)⟩,Z2042,(R u126 (R (R Z3206 u94 94) u125 125) 126),Z4933⟩,⟨⟨Z1148,(R Z7144 u99 99),Z1148,Z1148⟩,(R u45 Z2312 45),Z3527,(R Z5196 u20 20)⟩,⟨⟨Z1414,Z7705,Z1414,Z1414⟩,(R u49 Z2587 49),Z3758,(R (R Z5313 u20 20) u86 86)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5612,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R Z1788 u39 39),(R (R Z2969 u60 60) u62 62),Z4396⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6485,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2136,(R Z3263 u125 125),(R Z4965 u86 86)⟩,⟨⟨Z1205,(R Z7530 u98 98),Z1205,Z1205⟩,(R u109 Z2412 109),Z3569,Z5222⟩,⟨⟨(R u124 Z1454 124),(R Z7748 u98 98),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u124 Z2671 124),Z3830,(R (R Z5364 u20 20) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5377 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1469 29),(R Z7753 u98 98),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2682 49),Z3855⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R Z5624 u102 102),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,Z1820,(R u126 (R u124 Z2983 124) 126),Z4476⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6799,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u74 Z2178 74),Z3284,Z4972⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z7540,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R u109 (R u103 Z2423 103) 109),Z3579,Z5229⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5444 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1555 29),Z7797,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2820,(R Z4058 u20 20)⟩,⟨⟨Z545,(R Z5673 u102 102),Z545,Z545⟩,Z1836,(R u124 Z3035 124),Z4588⟩,⟨⟨Z985,(R Z6840 u98 98),Z985,Z985⟩,Z2243,(R u124 Z3309 124),Z5001⟩,⟨⟨(R u93 Z1292 93),(R Z7633 u98 98),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2496 49),Z3637,(R Z5259 u102 102)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5527,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u93 Z1593 93),Z2855,Z4232⟩,⟨⟨(R u16 Z571 16),(R Z5724 u102 102),(R u16 Z571 16),(R u16 Z571 16)⟩,(R Z1950 u6 6),(R u124 Z3094 124),(R Z4921 u20 20)⟩,⟨⟨Z1040,Z6864,Z1040,Z1040⟩,(R u124 Z2278 124),Z3488,Z5038⟩,⟨⟨Z1380,Z7672,Z1380,Z1380⟩,(R u49 Z2528 49),Z3710,(R Z5284 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z5591,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,(R u49 (R u1 Z1669 1) 49),Z2889,(R Z4298 u20 20)⟩,⟨⟨(R u16 Z729 16),(R Z5802 u102 102),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u103 (R u72 Z2063 72) 103),Z3216,(R Z4946 u20 20)⟩,⟨⟨Z1167,Z7352,Z1167,Z1167⟩,(R u45 Z2330 45),Z3534,(R Z5202 u20 20)⟩,⟨⟨(R (R Z1437 u20 20) u60 60),(R (R Z7733 u98 98) u99 99),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2602 113),Z3764,(R (R Z5326 u20 20) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5389 u20 20) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1477 29),(R Z7770 u99 99),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2734,Z3866⟩,⟨⟨Z512,Z5639,Z512,Z512⟩,Z1824,Z2999,Z4500⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z6819 u98 98),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,Z2198,(R u124 Z3295 124),Z4978⟩,⟨⟨Z1234,Z7544,Z1234,Z1234⟩,(R u16 Z2453 16),Z3589,Z5237⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5457 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1565 29),Z7801,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u103 Z2827 103),Z4096⟩,⟨⟨Z550,Z5698,Z550,Z550⟩,(R (R Z1865 u98 98) u99 99),(R u124 Z3081 124),(R Z4608 u102 102)⟩,⟨⟨Z1022,(R Z6846 u98 98),Z1022,Z1022⟩,Z2249,Z3335,Z5006⟩,⟨⟨Z1309,(R (R Z7643 u98 98) u99 99),Z1309,Z1309⟩,(R u113 Z2509 113),Z3644,Z5264⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5536,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1606,Z2866,(R (R Z4254 u20 20) u86 86)⟩,⟨⟨(R u16 Z582 16),Z5737,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u103 (R Z2024 u99 99) 103),(R u124 Z3098 124),Z4925⟩,⟨⟨(R u93 Z1083 93),Z6868,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u124 Z2288 124),Z3495,Z5046⟩,⟨⟨Z1406,(R Z7690 u98 98),Z1406,Z1406⟩,(R u49 Z2532 49),Z3719,Z5297⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z5599 u102 102),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,Z1723,(R u49 Z2895 49),(R Z4318 u86 86)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z5810 u102 102),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u72 Z2075 72),Z3235,(R Z4953 u86 86)⟩,⟨⟨Z1193,Z7493,Z1193,Z1193⟩,(R u45 Z2385 45),Z3546,(R Z5211 u86 86)⟩,⟨⟨Z1444,(R Z7741 u98 98),Z1444,Z1444⟩,(R u113 Z2614 113),Z3811,(R Z5335 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5407 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1490 93),(R Z7776 u99 99),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u126 Z2762 126),Z3881⟩,⟨⟨Z534,Z5653,Z534,Z534⟩,Z1828,(R u124 Z3026 124),Z4528⟩,⟨⟨(R Z959 u20 20),Z6823,(R Z959 u20 20),(R Z959 u20 20)⟩,Z2212,(R u126 (R u124 Z3301 124) 126),Z4987⟩,⟨⟨(R u72 Z1244 72),Z7587,(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2466,Z3614,Z5246⟩⟩,⟨⟨⟨Z141,(R Z5468 u86 86),Z141,Z141⟩,⟨(R u29 Z1569 29),Z7831,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u103 Z2833 103),(R Z4190 u20 20)⟩,⟨⟨Z559,Z5711,Z559,Z559⟩,(R Z1870 u98 98),(R u124 Z3085 124),Z4660⟩,⟨⟨Z1031,(R Z6850 u99 99),Z1031,Z1031⟩,Z2260,Z3353,Z5015⟩,⟨⟨(R u74 Z1349 74),(R Z7651 u98 98),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u113 Z2513 113),Z3671,Z5271⟩⟩,⟨⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5552 u102 102),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,(R u16 Z1626 16),Z2872,(R Z4266 u20 20)⟩,⟨⟨(R u74 Z593 74),Z5743,(R u74 Z593 74),(R u74 Z593 74)⟩,(R u103 (R Z2029 u99 99) 103),(R u124 Z3102 124),Z4930⟩,⟨⟨(R Z1118 u6 6),(R Z7130 u98 98),(R Z1118 u6 6),(R Z1118 u6 6)⟩,(R u45 Z2305 45),Z3503,(R (R Z5193 u20 20) u86 86)⟩,⟨⟨Z1410,(R Z7698 u99 99),Z1410,Z1410⟩,(R u113 Z2555 113),Z3732,Z5303⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),Z5607,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,Z1774,Z2946,Z4380⟩,⟨⟨(R u16 Z787 16),Z5853,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u109 Z2121 109),(R Z3259 u125 125),(R Z4960 u86 86)⟩,⟨⟨Z1199,(R (R Z7522 u98 98) u99 99),Z1199,Z1199⟩,(R u109 Z2409 109),Z3564,(R Z5216 u86 86)⟩,⟨⟨(R u124 Z1449 124),(R Z7745 u98 98),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u124 Z2659 124),Z3823,(R Z5358 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z5426 u86 86),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1502 29),(R Z7780 u99 99),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2796,Z3885⟩,⟨⟨Z541,Z5659,Z541,Z541⟩,Z1832,(R u124 Z3031 124),Z4552⟩,⟨⟨Z970,Z6832,Z970,Z970⟩,(R Z2239 u99 99),(R u126 Z3305 126),(R Z4993 u102 102)⟩,⟨⟨(R Z1249 u86 86),(R Z7598 u99 99),(R Z1249 u86 86),(R Z1249 u86 86)⟩,(R (R Z2485 u80 80) u110 110),Z3620,Z5253⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5502 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u93 Z1583 93),Z2843,Z4214⟩,⟨⟨Z563,(R Z5718 u102 102),Z563,Z563⟩,(R Z1946 u6 6),(R u124 Z3090 124),Z4692⟩,⟨⟨Z1035,Z6856,Z1035,Z1035⟩,(R u124 Z2271 124),Z3430,(R Z5023 u102 102)⟩,⟨⟨Z1368,(R Z7659 u99 99),Z1368,Z1368⟩,(R u113 Z2518 113),Z3677,(R Z5278 u102 102)⟩⟩,⟨⟨⟨(R u103 Z344 103),Z5572,(R u103 Z344 103),(R u103 Z344 103)⟩,(R (R Z1655 u80 80) u94 94),Z2878,(R Z4288 u20 20)⟩,⟨⟨Z611,Z5779,Z611,Z611⟩,Z2044,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4936⟩,⟨⟨Z1154,Z7151,Z1154,Z1154⟩,(R u109 Z2318 109),Z3528,(R Z5197 u20 20)⟩,⟨⟨Z1416,Z7711,Z1416,Z1416⟩,(R u49 Z2588 49),Z3759,(R (R Z5317 u20 20) u86 86)⟩⟩,⟨⟨⟨(R u78 (R u74 Z486 74) 78),Z5616,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,Z1789,(R Z2970 u60 60),Z4432⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6625,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2150,Z3264,Z4966⟩,⟨⟨Z1210,(R Z7531 u99 99),Z1210,Z1210⟩,(R u109 (R u103 Z2419 103) 109),Z3570,Z5223⟩,⟨⟨Z1456,(R Z7749 u98 98),Z1456,Z1456⟩,(R u124 Z2672 124),Z3843,(R Z5366 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z5378 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1470 29),(R Z7758 u98 98),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2708 113),Z3856⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z5632,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,Z1821,(R u126 (R u124 Z2984 124) 126),(R Z4480 u102 102)⟩,⟨⟨Z883,(R Z6808 u98 98),Z883,Z883⟩,(R (R Z2183 u98 98) u110 110),(R u126 (R u124 Z3291 124) 126),Z4973⟩,⟨⟨(R (R Z1227 u8 8) u20 20),Z7541,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,(R u109 Z2424 109),Z3581,Z5230⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5449 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1556 29),Z7798,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u103 Z2821 103),Z4080⟩,⟨⟨Z546,(R Z5674 u102 102),Z546,Z546⟩,Z1838,Z3044,(R Z4596 u102 102)⟩,⟨⟨Z986,(R Z6841 u98 98),Z986,Z986⟩,Z2244,Z3318,Z5002⟩,⟨⟨(R u93 Z1293 93),(R Z7634 u99 99),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2499 49),Z3639,Z5261⟩⟩,⟨⟨⟨Z176,Z5532,Z176,Z176⟩,(R u93 Z1594 93),Z2856,Z4236⟩,⟨⟨(R u16 Z572 16),Z5732,(R u16 Z572 16),(R u16 Z572 16)⟩,(R u103 Z2011 103),(R u124 Z3095 124),(R Z4922 u86 86)⟩,⟨⟨Z1041,Z6865,Z1041,Z1041⟩,(R u124 Z2284 124),Z3489,Z5041⟩,⟨⟨Z1383,Z7678,Z1383,Z1383⟩,(R u49 Z2529 49),Z3712,Z5292⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z5593,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,(R u49 (R u1 Z1675 1) 49),Z2890,(R Z4300 u20 20)⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5803 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u103 Z2064 103),Z3232,(R Z4947 u20 20)⟩,⟨⟨Z1170,(R Z7355 u98 98),Z1170,Z1170⟩,(R u45 Z2331 45),Z3536,(R Z5203 u20 20)⟩,⟨⟨(R (R Z1438 u20 20) u60 60),(R (R Z7734 u98 98) u99 99),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u113 Z2603 113),Z3774,(R Z5327 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5397 u20 20),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u29 Z1481 29),(R Z7773 u99 99),(R u29 Z1481 29),(R u29 Z1481 29)⟩,Z2750,Z3868⟩,⟨⟨Z518,Z5643,Z518,Z518⟩,Z1825,Z3018,Z4514⟩,⟨⟨(R Z933 u66 66),(R Z6820 u99 99),(R Z933 u66 66),(R Z933 u66 66)⟩,Z2203,(R u124 Z3297 124),Z4980⟩,⟨⟨(R u72 Z1235 72),Z7545,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u16 Z2454 16),Z3591,(R Z5238 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5458 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1566 29),Z7802,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u103 Z2829 103),Z4104⟩,⟨⟨Z551,Z5701,Z551,Z551⟩,(R (R Z1866 u98 98) u99 99),(R u124 Z3082 124),(R Z4620 u102 102)⟩,⟨⟨Z1024,(R Z6847 u98 98),Z1024,Z1024⟩,Z2253,Z3339,Z5007⟩,⟨⟨Z1322,(R Z7644 u98 98),Z1322,Z1322⟩,(R u113 Z2510 113),Z3647,Z5267⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5537,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u16 Z1623 16),Z2867,(R (R Z4256 u20 20) u86 86)⟩,⟨⟨(R u16 Z583 16),Z5738,(R u16 Z583 16),(R u16 Z583 16)⟩,(R u103 (R Z2025 u99 99) 103),(R u124 Z3099 124),Z4926⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z7087,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,(R u45 Z2299 45),Z3496,Z5047⟩,⟨⟨Z1407,(R Z7691 u98 98),Z1407,Z1407⟩,(R u113 Z2549 113),Z3722,Z5298⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z5601,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,Z1733,(R u113 Z2921 113),(R Z4332 u86 86)⟩,⟨⟨(R Z776 u77 77),Z5842,(R Z776 u77 77),(R Z776 u77 77)⟩,(R u72 Z2076 72),Z3237,(R Z4954 u86 86)⟩,⟨⟨Z1195,Z7504,Z1195,Z1195⟩,(R u45 Z2386 45),Z3547,(R Z5212 u86 86)⟩,⟨⟨Z1445,(R Z7742 u98 98),Z1445,Z1445⟩,(R u113 Z2616 113),Z3813,(R Z5341 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5408 u20 20),Z88,Z88⟩,⟨(R u93 Z1493 93),(R Z7777 u99 99),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u126 Z2771 126),Z3882⟩,⟨⟨Z536,(R Z5654 u102 102),Z536,Z536⟩,Z1829,(R u124 Z3028 124),Z4532⟩,⟨⟨(R Z960 u20 20),Z6824,(R Z960 u20 20),(R Z960 u20 20)⟩,(R Z2236 u99 99),(R u126 (R u124 Z3302 124) 126),Z4990⟩,⟨⟨Z1245,(R Z7589 u98 98),Z1245,Z1245⟩,Z2469,Z3615,Z5247⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5476 u86 86) u102 102),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R u93 Z1580 93),Z2835,(R Z4196 u86 86)⟩,⟨⟨Z560,Z5712,Z560,Z560⟩,Z1871,(R u124 Z3086 124),Z4672⟩,⟨⟨Z1032,(R Z6853 u99 99),Z1032,Z1032⟩,(R Z2263 u60 60),Z3357,Z5016⟩,⟨⟨(R Z1355 u94 94),(R Z7652 u99 99),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u113 Z2514 113),Z3672,Z5272⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z5553 u102 102),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1628,Z2873,(R Z4270 u20 20)⟩,⟨⟨(R u74 Z595 74),Z5746,(R u74 Z595 74),(R u74 Z595 74)⟩,Z2030,(R u45 (R u29 Z3121 29) 45),Z4931⟩,⟨⟨(R Z1119 u6 6),(R Z7136 u98 98),(R Z1119 u6 6),(R Z1119 u6 6)⟩,(R u45 Z2306 45),Z3505,(R Z5194 u20 20)⟩,⟨⟨Z1411,(R Z7699 u99 99),Z1411,Z1411⟩,(R u113 Z2557 113),Z3733,Z5306⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5608 u102 102),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R Z1786 u39 39),(R (R Z2967 u60 60) u62 62),Z4384⟩,⟨⟨(R u16 Z796 16),Z5859,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u109 Z2122 109),(R Z3260 u125 125),(R Z4961 u86 86)⟩,⟨⟨Z1201,(R Z7523 u98 98),Z1201,Z1201⟩,(R u109 (R u103 Z2410 103) 109),Z3566,(R Z5217 u86 86)⟩,⟨⟨Z1450,(R Z7746 u98 98),Z1450,Z1450⟩,Z2660,Z3826,(R Z5359 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5432 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1505 29),(R Z7781 u99 99),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2805,Z3886⟩,⟨⟨Z542,(R Z5663 u102 102),Z542,Z542⟩,Z1833,(R u124 Z3032 124),Z4568⟩,⟨⟨Z979,Z6833,Z979,Z979⟩,(R Z2240 u99 99),(R u126 Z3306 126),Z4996⟩,⟨⟨(R u29 Z1255 29),(R Z7604 u99 99),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2487 u80 80) u110 110),Z3632,Z5254⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5510,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,(R u93 Z1590 93),Z2844,Z4216⟩,⟨⟨Z564,(R Z5719 u102 102),Z564,Z564⟩,(R Z1947 u6 6),(R u124 Z3091 124),Z4694⟩,⟨⟨Z1036,Z6857,Z1036,Z1036⟩,(R u124 Z2274 124),Z3469,(R Z5024 u102 102)⟩,⟨⟨Z1369,Z7660,Z1369,Z1369⟩,(R u113 Z2519 113),Z3679,(R Z5279 u102 102)⟩⟩,⟨⟨⟨(R u103 Z345 103),Z5577,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1656 u80 80) u94 94),Z2883,(R Z4290 u20 20)⟩,⟨⟨(R Z616 u80 80),Z5782,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2047,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R (R Z4937 u20 20) u86 86)⟩,⟨⟨Z1155,Z7157,Z1155,Z1155⟩,(R u109 Z2319 109),Z3530,(R Z5198 u20 20)⟩,⟨⟨Z1419,Z7717,Z1419,Z1419⟩,(R u49 Z2589 49),Z3761,(R (R (R Z5318 u20 20) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u74 Z488 74),(R Z5618 u102 102),(R u74 Z488 74),(R u74 Z488 74)⟩,(R Z1791 u39 39),(R (R Z2972 u60 60) u62 62),Z4452⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6796 u98 98),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2158 u10 10),Z3272,Z4967⟩,⟨⟨Z1216,(R Z7532 u99 99),Z1216,Z1216⟩,(R u109 Z2420 109),Z3572,Z5224⟩,⟨⟨(R u124 Z1457 124),(R Z7750 u98 98),(R u124 Z1457 124),(R u124 Z1457 124)⟩,Z2673,Z3847,(R Z5368 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z5381 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1473 29),(R Z7767 u98 98),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2713 113),Z3857⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z5634,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,Z1822,(R u126 (R u124 Z2985 124) 126),Z4488⟩,⟨⟨(R Z906 u20 20),(R Z6809 u99 99),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2189,(R u126 Z3292 126),Z4974⟩,⟨⟨Z1232,Z7542,Z1232,Z1232⟩,Z2435,Z3582,Z5234⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5454 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1557 29),Z7799,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2822,Z4084⟩,⟨⟨Z547,(R Z5675 u102 102),Z547,Z547⟩,Z1863,Z3051,(R Z4600 u102 102)⟩,⟨⟨Z988,(R Z6842 u98 98),Z988,Z988⟩,Z2246,Z3328,(R Z5003 u102 102)⟩,⟨⟨Z1304,Z7635,Z1304,Z1304⟩,(R u49 Z2505 49),Z3641,Z5262⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5533 u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u93 Z1595 93),Z2860,Z4240⟩,⟨⟨Z574,Z5733,Z574,Z574⟩,(R u103 Z2013 103),(R u124 Z3096 124),Z4923⟩,⟨⟨Z1042,Z6866,Z1042,Z1042⟩,(R u124 Z2285 124),Z3491,Z5042⟩,⟨⟨Z1394,(R (R Z7688 u98 98) u99 99),Z1394,Z1394⟩,(R u49 Z2530 49),Z3713,Z5293⟩⟩,⟨⟨⟨(R u72 Z385 72),Z5597,(R u72 Z385 72),(R u72 Z385 72)⟩,(R u113 (R u65 Z1704 65) 113),Z2891,(R Z4310 u20 20)⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5806 u102 102),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u103 (R u72 Z2065 72) 103),Z3233,(R Z4948 u20 20)⟩,⟨⟨Z1180,(R Z7363 u99 99),Z1180,Z1180⟩,(R u45 Z2334 45),Z3540,(R Z5204 u20 20)⟩,⟨⟨(R (R Z1439 u20 20) u60 60),(R (R Z7735 u98 98) u99 99),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u113 Z2605 113),Z3793,(R Z5330 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5399 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1483 29),(R Z7774 u99 99),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2756 u62 62),Z3875⟩,⟨⟨Z522,Z5646,Z522,Z522⟩,Z1826,(R Z3021 u60 60),Z4516⟩,⟨⟨(R (R Z934 u66 66) u86 86),Z6821,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,Z2206,Z3299,(R Z4982 u102 102)⟩,⟨⟨Z1236,Z7551,Z1236,Z1236⟩,(R u16 Z2455 16),Z3596,Z5242⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5459 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1567 29),Z7807,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u103 Z2830 103),Z4108⟩,⟨⟨Z556,(R Z5708 u102 102),Z556,Z556⟩,(R (R Z1867 u98 98) u99 99),(R u124 Z3083 124),Z4652⟩,⟨⟨Z1025,(R Z6848 u99 99),Z1025,Z1025⟩,Z2255,Z3351,Z5008⟩,⟨⟨(R Z1330 u10 10),(R Z7645 u98 98),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u113 Z2511 113),Z3649,(R Z5268 u102 102)⟩⟩,⟨⟨⟨Z300,Z5541,Z300,Z300⟩,Z1624,Z2870,(R Z4258 u20 20)⟩,⟨⟨(R u16 Z584 16),Z5739,(R u16 Z584 16),(R u16 Z584 16)⟩,(R u103 (R Z2026 u99 99) 103),(R u124 Z3100 124),Z4927⟩,⟨⟨Z1108,Z7116,Z1108,Z1108⟩,(R u45 Z2302 45),Z3498,Z5050⟩,⟨⟨Z1408,(R Z7696 u98 98),Z1408,Z1408⟩,(R u113 Z2552 113),Z3725,Z5299⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),Z5603,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,Z1736,(R u113 Z2928 113),(R Z4352 u86 86)⟩,⟨⟨(R u16 Z783 16),Z5843,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u45 Z2084 45),Z3246,(R Z4955 u86 86)⟩,⟨⟨Z1196,Z7514,Z1196,Z1196⟩,(R u45 Z2394 45),Z3550,(R (R Z5213 u86 86) u102 102)⟩,⟨⟨(R u124 Z1446 124),(R Z7743 u98 98),(R u124 Z1446 124),(R u124 Z1446 124)⟩,Z2628,Z3817,(R Z5347 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5411 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z7778 u99 99),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R (R Z2783 u86 86) u102 102),Z3883⟩,⟨⟨Z537,Z5656,Z537,Z537⟩,Z1830,(R u124 Z3029 124),Z4536⟩,⟨⟨Z967,(R Z6829 u98 98),Z967,Z967⟩,(R Z2237 u99 99),(R u126 (R u124 Z3303 124) 126),Z4991⟩,⟨⟨(R u72 Z1246 72),(R Z7590 u98 98),(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R (R Z2483 u80 80) u110 110),Z3617,Z5248⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5494 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u93 Z1581 93),Z2840,Z4200⟩,⟨⟨Z561,Z5713,Z561,Z561⟩,(R u109 (R u103 Z1911 103) 109),(R u124 Z3087 124),Z4676⟩,⟨⟨Z1033,(R Z6854 u99 99),Z1033,Z1033⟩,(R Z2267 u60 60),Z3359,Z5017⟩,⟨⟨Z1360,(R Z7653 u99 99),Z1360,Z1360⟩,(R u113 Z2516 113),Z3674,Z5273⟩⟩,⟨⟨⟨(R u103 (R u72 Z335 72) 103),(R Z5554 u102 102),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,(R (R Z1653 u80 80) u94 94),Z2875,(R Z4272 u20 20)⟩,⟨⟨(R u74 Z605 74),Z5749,(R u74 Z605 74),(R u74 Z605 74)⟩,Z2041,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4932⟩,⟨⟨(R Z1121 u6 6),(R Z7138 u99 99),(R Z1121 u6 6),(R Z1121 u6 6)⟩,(R u45 Z2308 45),Z3506,(R Z5195 u20 20)⟩,⟨⟨Z1413,(R Z7704 u99 99),Z1413,Z1413⟩,(R u49 Z2578 49),Z3756,Z5309⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z5611,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R Z1787 u39 39),(R (R Z2968 u60 60) u62 62),(R Z4388 u102 102)⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z5865,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,Z2133,(R Z3261 u125 125),(R Z4962 u86 86)⟩,⟨⟨Z1203,(R Z7524 u98 98),Z1203,Z1203⟩,(R u109 Z2411 109),Z3568,(R Z5221 u86 86)⟩,⟨⟨(R u124 Z1452 124),(R Z7747 u98 98),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u124 Z2662 124),Z3829,(R Z5363 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z5434 u86 86) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1553,(R Z7786 u99 99),Z1553,Z1553⟩,Z2809,(R Z3910 u20 20)⟩,⟨⟨Z543,Z5667,Z543,Z543⟩,Z1834,(R u124 Z3033 124),Z4570⟩,⟨⟨Z980,Z6838,Z980,Z980⟩,(R Z2241 u99 99),(R u124 Z3307 124),Z4997⟩,⟨⟨(R u93 Z1281 93),Z7605,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2490 49),Z3633,Z5257⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5516,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u93 Z1591 93),Z2849,(R Z4220 u102 102)⟩,⟨⟨Z565,(R Z5720 u102 102),Z565,Z565⟩,(R Z1948 u6 6),(R u124 Z3092 124),Z4696⟩,⟨⟨Z1037,Z6862,Z1037,Z1037⟩,(R u124 Z2276 124),Z3470,(R Z5028 u102 102)⟩,⟨⟨Z1370,Z7663,Z1370,Z1370⟩,(R u113 Z2521 113),Z3707,(R Z5280 u102 102)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z5580,(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1658 u80 80) u94 94),Z2884,(R Z4294 u20 20)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5798 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u103 Z2061 103),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z4941 u20 20)⟩,⟨⟨Z1158,Z7312,Z1158,Z1158⟩,(R u109 Z2322 109),Z3531,(R (R Z5199 u20 20) u102 102)⟩,⟨⟨Z1425,Z7726,Z1425,Z1425⟩,(R u49 Z2590 49),Z3762,(R (R Z5322 u20 20) u86 86)⟩⟩,⟨⟨⟨(R u78 (R u74 Z491 74) 78),(R Z5619 u102 102),(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,Z1818,(R u126 (R u124 Z2973 124) 126),Z4456⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6797 u99 99),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2159 u10 10),Z3273,Z4968⟩,⟨⟨(R Z1223 u20 20),(R Z7538 u99 99),(R Z1223 u20 20),(R Z1223 u20 20)⟩,(R u109 Z2421 109),Z3575,Z5225⟩,⟨⟨(R u124 Z1458 124),(R Z7751 u98 98),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u124 Z2674 124),Z3852,(R Z5375 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15769 ok15769)
