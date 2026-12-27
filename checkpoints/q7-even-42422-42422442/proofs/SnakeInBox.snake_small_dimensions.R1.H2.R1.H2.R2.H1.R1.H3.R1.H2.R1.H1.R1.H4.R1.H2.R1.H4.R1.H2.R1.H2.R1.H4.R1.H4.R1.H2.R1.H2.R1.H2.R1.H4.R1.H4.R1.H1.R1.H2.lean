import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s39463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507192074417) (lf 7674638258362913259556) (lf 57349)) (node (lf 101715094462601) (lf 3244397) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 7822284261949826400280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704818709) (lf 747682760227078164) (lf 5704818709) (lf 5704818709))) (node (node (lf 11208351879) (lf 17249001717) (lf 9445669805729839185958) (lf 11208351879)) (node (lf 1035927981531652258) (lf 819744752580083736) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341871) (lf 116559910174766) (lf 8523341871) (lf 8523341871)) (node (lf 6510321693) (lf 1071953478740197424) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980976582788) (lf 3195139) (lf 8781713142954398154832) (lf 7527046286980976582788)) (node (lf 8707709974640019669132) (lf 1008905283517022260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 7674593206973476683784) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801187861) (lf 3424565) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564863632) (lf 123154966773776) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8707854109071898132676) (lf 7896161336625625464904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 8707601871202370748430) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1138823) (lf 9445818464106941382832) (lf 7674728330355460833316) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 3195253) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 94568469331996) (lf 12416639157) (lf 12416639157)) (node (lf 5839151127) (lf 882790749182656534) (lf 5839151127) (lf 5839151127))) (node (node (lf 110511187370119) (lf 1040507) (lf 9445615768031868780592) (lf 110511187370119)) (node (lf 7046832165) (lf 864780749122306076) (lf 7046832165) (lf 7046832165)) (node (lf 141300197744825) (lf 116560447045686) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523620447) (lf 936856485035114564) (lf 8523620447) (lf 8523620447))) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 918844286085726280) (lf 105015240155279) (lf 105015240155279)) (node (lf 4899512329) (lf 8855301942174068244526) (lf 4899512329) (lf 4899512329)) (node (lf 16443547813) (lf 7674728314962298044424) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3522881) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 7822230214356251344912) (lf 64324987297813) (lf 64324987297813)) (node (lf 999913480043151502) (lf 698136016694919176) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13503584177088541540398) (lf 7674584206371291693076) (lf 13503584177088541540398) (lf 13503584177088541540398)))) (node (node (node (lf 2483134469) (lf 16443662549) (lf 8781587017975575740452) (lf 2483134469)) (node (lf 6510092313) (lf 3408255) (lf 6510092313) (lf 6510092313)) (node (lf 1548467) (lf 7895981168451274506268) (lf 1548467) (lf 1548467)) (node (lf 1108007568553853078) (lf 891802894427799588) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 13624254603) (lf 115457138711704186097745982) (lf 9076680890955053170744) (lf 13624254603)) (node (lf 11745452171) (lf 13423108168) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 1107999867945271376) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44533509398541) (lf 3211543) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622125) (lf 1008923975214694486) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107132035209) (lf 8855337974269622157364) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 6493992581253686394892) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 3391821) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 8855391997673941401616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632368042000) (lf 698136016963354636) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718383) (lf 6125057705276382412822) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1105927) (lf 13798700558169410289718) (lf 7305703377987562766374) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 819744752043212816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 8265105201110486532124) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 828753601303609382) (lf 778315) (lf 778315))) (node (node (lf 95118293049483) (lf 17249067201) (lf 8560226106682844512324) (lf 95118293049483)) (node (lf 97318390292645) (lf 864785697394393132) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 7822203208151649861676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 5534689829625983565832) (lf 1925349) (lf 1925349))) (node (node (lf 7674638247921714299016) (lf 3227943) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7583703057) (lf 6420169578360718196752) (lf 7583703057) (lf 7583703057)) (node (lf 42336231399437) (lf 7527172407557188288576) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 8560181039900245147660) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3825410071) (lf 3342681) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 109961363914776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178579089) (lf 1107970729880502284) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084186161) (lf 8560181045397803286550) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 155655) (lf 132507057856721) (lf 9076590807967389319204) (lf 155655)) (node (lf 101165338640532) (lf 3162479) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558581) (lf 9371810764144247308312) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 891797948303196180) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 13356032135) (lf 17249001657) (lf 9445831935316424818726) (lf 13356032135)) (node (lf 3288653861) (lf 900803493190197272) (lf 3288653861) (lf 3288653861)) (node (lf 12819292335) (lf 100067638165556) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 882806692436803640) (lf 15101305045) (lf 15101305045))) (node (node (lf 9961448974183116652550) (lf 3285391) (lf 9076861061328427384936) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 963870386754863158) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 8265096202707324796972) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 6789194527430081380360) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840616371656237060) (lf 3424567) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170899) (lf 7084324422609508073488) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 8855446071655795523656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 9445525677347623534606) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 1204363) (lf 7852679251) (lf 9002893903664964468772) (lf 1204363)) (node (lf 990878240020267148) (lf 3162487) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288703129) (lf 105563585773596) (lf 106115288703129) (lf 106115288703129)) (node (lf 7986667543) (lf 1062934734277804054) (lf 7986667543) (lf 7986667543))) (node (node (lf 110511187435657) (lf 16443613405) (lf 8560226095687728234544) (lf 110511187435657)) (node (lf 3825606665) (lf 963877533110681628) (lf 3825606665) (lf 3825606665)) (node (lf 141300197695665) (lf 139650191573046) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114603743) (lf 1098986071620747332) (lf 17114603743) (lf 17114603743))) (node (node (lf 44531361898509) (lf 3293453) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971431) (lf 1008916280780783688) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874249) (lf 7896161322331974303790) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 8560181037701221892104) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230218758660702340) (lf 3227973) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 8264961079325340647440) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978770662473870) (lf 747682759421771784) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735783) (lf 9076536755975767752724) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 4630814725) (lf 2007269) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 1297089473536000016) (lf 3211649) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1564843) (lf 7527091322972686172188) (lf 1564843) (lf 1564843)) (node (lf 5839167513) (lf 1044925280483049499) (lf 5839167513) (lf 5839167513))) (node (node (lf 24740957888523) (lf 1153061708850118846) (lf 9445624779629170049080) (lf 24740957888523)) (node (lf 26941055131661) (lf 14228676692) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668560) (lf 1099005862830047336) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 5436219409) (lf 3391773) (lf 5436219409) (lf 5436219409)) (node (lf 3288719377) (lf 1080987066810892384) (lf 3288719377) (lf 3288719377)) (node (lf 1044945627757707400) (lf 8265096207105371308084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 7674584201973245181964) (lf 16577781959) (lf 16577781959))) (node (node (lf 819738705199775878) (lf 3211601) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002857885867424645268) (lf 85772107743256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901350691461164236816) (lf 738675560435449868) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 70926084202605) (lf 7305649325995941199894) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 4764803079) (lf 16577880279) (lf 9002803832771928522790) (lf 4764803079)) (node (lf 1026919682631049378) (lf 918841536031588368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 1044926383417786406) (lf 1827037) (lf 1827037))) (node (node (lf 112709673787525) (lf 141304358772929) (lf 9076861041537218084932) (lf 112709673787525)) (node (lf 97318390243469) (lf 963877534184423468) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 7896017206044386557996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3424553) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 7895909104260166680592) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162573) (lf 9371846814931498893376) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 9445669791436188024844) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410071) (lf 3490139) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 123155503644696) (lf 105015777091735) (lf 105015777091735)) (node (lf 132506252353681) (lf 738675560569667598) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 7231871364596804927524) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 286739) (lf 132507057660081) (lf 7674674287159932289060) (lf 286739)) (node (lf 237595) (lf 3285391) (lf 237595) (lf 237595)) (node (lf 35737953558553) (lf 7896125281440327368728) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 1071941933398343700) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 4899020807) (lf 16443580601) (lf 8560118009296671146032) (lf 4899020807)) (node (lf 3825606695) (lf 1008895936929988632) (lf 3825606695) (lf 3825606695)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1062950677531951160) (lf 14832804045) (lf 14832804045))) (node (node (lf 96216999387275) (lf 3482023) (lf 9445840980998586548332) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 918839888039215168) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535120453641) (lf 9371954890327439704108) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 8560081958509419560968) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670547) (lf 3440955) (lf 117108525670547) (lf 117108525670547)) (node (lf 8929043885775664726162) (lf 7895981161854204739600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027382927) (lf 8855446073854818779212) (lf 14027382927) (lf 14027382927)) (node (lf 15906676909) (lf 8560181040999756775438) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597587) (lf 16577880243) (lf 8560181053094384680996) (lf 1597587)) (node (lf 1946361873) (lf 3309943) (lf 1946361873) (lf 1946361873)) (node (lf 864792845495992472) (lf 117658213859356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 118211661586583) (lf 747687708499165220) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 900803498022609030) (lf 140753864851644) (lf 9076861030542101807152) (lf 900803498022609030)) (node (lf 10920940896786848202788) (lf 13087637548) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1153027620231151792) (lf 117660629778496) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 1044943975603830854) (lf 1843297) (lf 1843297))) (node (node (lf 3288473615) (lf 3244303) (lf 3288473615) (lf 3288473615)) (node (lf 7010555477762724118670) (lf 1080976073842098252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128106595147973) (lf 7822239241346715402292) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 9076861008551869251592) (lf 7449927751) (lf 7449927751))) (node (node (lf 47830433718291) (lf 3162439) (lf 47830433718291) (lf 47830433718291)) (node (lf 103916265447589) (lf 7896107262643771342864) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 891797947497889800) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 8560081965106489327636) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 13221568645) (lf 16443547861) (lf 9445777891021384646692) (lf 13221568645)) (node (lf 1351843) (lf 9663963152) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 7527172387765978988572) (lf 1400987) (lf 1400987)) (node (lf 6510256153) (lf 1071946881670430756) (lf 6510256153) (lf 6510256153))) (node (node (lf 42334217805837) (lf 2105473) (lf 8781713129760258621496) (lf 42334217805837)) (node (lf 59926672416781) (lf 15033720928) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926681115941660810297348) (lf 123159664394326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1108015258624950299) (lf 942181) (lf 942181))) (node (node (lf 114908697059465) (lf 3178785) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477613) (lf 83572547584016) (lf 4362477613) (lf 4362477613)) (node (lf 1679563) (lf 8265042165009354391606) (lf 1679563) (lf 1679563)) (node (lf 7584161865) (lf 9445471633052583362572) (lf 7584161865) (lf 7584161865))) (node (node (lf 963870386017198214) (lf 3342673) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 65424767508519) (lf 7822122132363240767512) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 828747552983023628) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913489) (lf 8781388851895389683734) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2617434119) (lf 17114783927) (lf 8560118003799113007142) (lf 2617434119)) (node (lf 1368103) (lf 1008895936393117712) (lf 1368103) (lf 1368103)) (node (lf 1548461) (lf 117659287601196) (lf 1548461) (lf 1548461)) (node (lf 1827027) (lf 1107976778201088038) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 17248952545) (lf 9445777909713082318918) (lf 95118293049477)) (node (lf 130304007577741) (lf 1080971124496269356) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430052551) (lf 7379562415175108132908) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 7674584199774221926408) (lf 1925315) (lf 1925315))) (node (node (lf 14161191059) (lf 3440941) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 95667175669776) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114897932) (lf 8855392024062220468288) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 6051207674188580175886) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 3162467) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 7527046284777389129752) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 882790748645785614) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991730552880) (lf 8707610890496253411364) (lf 111225898279995991730552880) (lf 111225898279995991730552880))))) (node (node (node (node (lf 1138821) (lf 141303419117745) (lf 9002839860469435924516) (lf 1138821)) (node (lf 1286173) (lf 3408241) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 8265105198911463276568) (lf 4362543129) (lf 4362543129)) (node (lf 1098995421161226388) (lf 747682760361295894) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 4899151881) (lf 140753999134904) (lf 7305793455477668479024) (lf 4899151881)) (node (lf 7046897703) (lf 13087506460) (lf 7046897703) (lf 7046897703)) (node (lf 8657575993) (lf 139650057355316) (lf 8657575993) (lf 8657575993)) (node (lf 14832738461) (lf 1153022668266995739) (lf 14832738461) (lf 14832738461))) (node (node (lf 11745239183) (lf 3211529) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510375) (lf 1008911880586788928) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416069) (lf 8264961095818015064110) (lf 5436416069) (lf 5436416069)) (node (lf 16443613413) (lf 7305739390291907379208) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516071190661) (lf 3350935) (lf 99516071190661) (lf 99516071190661)) (node (lf 29140480991253) (lf 7527055287578597376016) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845511) (lf 9371954912317672259668) (lf 16040845511) (lf 16040845511)) (node (lf 69826572574767) (lf 6493992585651732906004) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1409359877) (lf 1675403390463279188) (lf 9076689887159191650340) (lf 1409359877)) (node (lf 6509797393) (lf 3219847) (lf 6509797393) (lf 6509797393)) (node (lf 516139) (lf 6715389547731715719196) (lf 516139) (lf 516139)) (node (lf 1108007568553951430) (lf 828752501791981604) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 2885804043) (lf 2089087) (lf 9445840948013237714992) (lf 2885804043)) (node (lf 3154485291) (lf 12215148598) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 112163608428616) (lf 565315) (lf 565315)) (node (lf 1056865) (lf 1044949473161969744) (lf 1056865) (lf 1056865))) (node (node (lf 26939175837705) (lf 3195157) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781505959783715618958) (lf 1008922877850550356) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 8265006135112823734324) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 6051171644292049518604) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546404981246148614) (lf 3293511) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 7822338300747308433424) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 1071941932593037320) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 7305793440084505690132) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 11074183301) (lf 69826975031351) (lf 9076870031144286797860) (lf 11074183301)) (node (lf 1351717) (lf 774698305241579536) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 7822338307344378200092) (lf 4362575901) (lf 4362575901)) (node (lf 1549285556453179416) (lf 1107975676541976612) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 81000834017453136398098436) (lf 70926084087873) (lf 9445831945212029468728) (lf 81000834017453136398098436)) (node (lf 90673421184014633310388236) (lf 17046986878) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747289221) (lf 139653010145376) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 1108016360619688046) (lf 942187) (lf 942187))) (node (node (lf 114910844559501) (lf 3227941) (lf 114910844559501) (lf 114910844559501)) (node (lf 62126769446957) (lf 7895891089861657165840) (lf 62126769446957) (lf 62126769446957)) (node (lf 1663115) (lf 8265105215404137693238) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 9445561705045130936332) (lf 16175145189) (lf 16175145189))) (node (node (lf 13745439023113) (lf 3211609) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 95667712540696) (lf 34638307581975) (lf 34638307581975)) (node (lf 16175079633) (lf 1044920335097200652) (lf 16175079633) (lf 16175079633)) (node (lf 62129856716849) (lf 9445525681745670045718) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 10134560903) (lf 140204310421719) (lf 9445615762534310641702) (lf 10134560903)) (node (lf 127005875364007) (lf 734172511369134104) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592303) (lf 98967723868206) (lf 4362592303) (lf 4362592303)) (node (lf 1728667) (lf 891809493645049904) (lf 1728667) (lf 1728667))) (node (node (lf 7526974222789667537028) (lf 17248952513) (lf 9445831952908610863174) (lf 7526974222789667537028)) (node (lf 6936768500368374268044) (lf 1008901984982138926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118210990497927) (lf 7896107278036934131756) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 6494001586253917896712) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29138736029715) (lf 3408175) (lf 29138736029715) (lf 29138736029715)) (node (lf 864788446912544912) (lf 109960827043856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724033677) (lf 9371954901322555981888) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177963) (lf 7231862345302922264590) (lf 16175177963) (lf 16175177963))) (node (node (lf 466969) (lf 3228009) (lf 466969) (lf 466969)) (node (lf 135801968320663) (lf 7822230218754297856024) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 1071941932995690510) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 9445480653445977653284) (lf 132507192107217) (lf 132507192107217)))))) (node (node (node (node (node (lf 90117) (lf 141303419363537) (lf 8560081973902582349860) (lf 90117)) (node (lf 101715094446217) (lf 3260781) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 7896071238244798824472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433429) (lf 792718756500865044) (lf 7852433429) (lf 7852433429))) (node (node (lf 13355835527) (lf 16577896681) (lf 9445777892120896274470) (lf 13355835527)) (node (lf 1035923583015338118) (lf 864780748853870616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575607) (lf 117659421818926) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1098975076504469552) (lf 6241820749) (lf 6241820749))) (node (node (lf 1171471) (lf 3219847) (lf 9076861048134287851600) (lf 1171471)) (node (lf 8707709976289488437388) (lf 864791194952532022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 8265060173910305767468) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149))) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 131951059927056) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 8265096218100487585864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 8781388847497343172622) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 1204359) (lf 9445818463007429755056) (lf 8560172045895129923620) (lf 1204359)) (node (lf 103914386137229) (lf 3277173) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288719513) (lf 95667980976156) (lf 106115288719513) (lf 106115288719513)) (node (lf 6376054807) (lf 891797948437413910) (lf 6376054807) (lf 6376054807))) (node (node (lf 84122371432581) (lf 1007731) (lf 7674737344151785357360) (lf 84122371432581)) (node (lf 3825508361) (lf 878307490923020316) (lf 3825508361) (lf 3825508361)) (node (lf 141300197744817) (lf 117659958689846) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523604055) (lf 1044942876092203076) (lf 8523604055) (lf 8523604055))) (node (node (lf 9346855575561) (lf 3195149) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458762415) (lf 918844288233209928) (lf 131404458762415) (lf 131404458762415)) (node (lf 57729259970569) (lf 8265042160611307880494) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 8264952072126085890064) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071971074081079438) (lf 698139315229851656) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13503584176538450182190) (lf 8560027921910960783380) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 4630618117) (lf 16443662517) (lf 9002947946860493013028) (lf 4630618117)) (node (lf 6510092305) (lf 3441023) (lf 6510092305) (lf 6510092305)) (node (lf 1548459) (lf 8264916049926136627228) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 936838887815544859) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624270987) (lf 115457101795695841518534718) (lf 9445615772429915291704) (lf 13624270987)) (node (lf 15772016811) (lf 13422362691) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 139651399532616) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 1153035864219058256) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 3288473609) (lf 3277079) (lf 3288473609) (lf 3288473609)) (node (lf 26941189365777) (lf 1008923977362178134) (lf 26941189365777) (lf 26941189365777)) (node (lf 1044949476249747652) (lf 7822338320538517733428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577847527) (lf 6789140486433576091660) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 3457357) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 8265105194513416765456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716465226405969936) (lf 698139315498287116) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9372026984762366017710) (lf 6493992586751244533782) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1006706695) (lf 13798732086115580952630) (lf 7674638259462424887334) (lf 1006706695)) (node (lf 99517413499013) (lf 864780748316999696) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 9371954881531346681884) (lf 12953559213) (lf 12953559213)) (node (lf 778267) (lf 882796796832153638) (lf 778267) (lf 778267))) (node (node (lf 112710479093899) (lf 17249067249) (lf 8707800059272789360708) (lf 112710479093899)) (node (lf 97318390292621) (lf 918828887084204067) (lf 97318390292621) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 8264925065921484406828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 6789068426640514777096) (lf 1876163) (lf 1876163))) (node (node (lf 936845489248256140) (lf 3260711) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 62126769446929) (lf 6715317483540607893520) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928551710733) (lf 7822320312737077985344) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 9445624755439914237964) (lf 1925227) (lf 1925227))) (node (node (lf 204823) (lf 3359067) (lf 204823) (lf 204823)) (node (lf 101717107957927) (lf 112160387203096) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 1153006726154289164) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 9076861016248450646038) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 548871) (lf 132507057856689) (lf 9445525689442251440164) (lf 548871)) (node (lf 828746454143238280) (lf 3211631) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655861) (lf 7527172385566955733016) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 936833944576983060) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 7305658333200028598407) (lf 16577798329) (lf 7231952435987167510576) (lf 7305658333200028598407)) (node (lf 3825524773) (lf 954846689523687448) (lf 3825524773) (lf 3825524773)) (node (lf 17114325175) (lf 105565196386356) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 891813891691561016) (lf 15101305037) (lf 15101305037))) (node (node (lf 1215997189231337482) (lf 3318163) (lf 9076870070726705397868) (lf 1215997189231337482)) (node (lf 61026184060943) (lf 963877534855512118) (lf 61026184060943) (lf 61026184060943)) (node (lf 40136939708425) (lf 8855392013067104190508) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 7231916385199915925512) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321931657363) (lf 3277113) (lf 86321931657363) (lf 86321931657363)) (node (lf 16308936883) (lf 7379472327789397770256) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 9371954905720602493000) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 9445561706144642564110) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 1335435) (lf 16577896691) (lf 9076680879959936892964) (lf 1335435)) (node (lf 990895282651873428) (lf 3211639) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526453) (lf 109961632350236) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 1071941933532561430) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 684626317392527492) (lf 16443613373) (lf 9445669811227397324848) (lf 684626317392527492)) (node (lf 7046897713) (lf 1008895937198424092) (lf 7046897713) (lf 7046897713)) (node (lf 869299194305118384) (lf 109964048269376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1827031) (lf 1107993270875504708) (lf 1827031) (lf 1827031))) (node (node (lf 1140973577) (lf 3326221) (lf 1140973577) (lf 1140973577)) (node (lf 105015105872015) (lf 954875276826345507) (lf 105015105872015) (lf 105015105872015)) (node (lf 7047028745) (lf 8855392014166615818286) (lf 7047028745) (lf 7047028745)) (node (lf 7047274567) (lf 9445624753240890982408) (lf 7047274567) (lf 7047274567))) (node (node (lf 7822230220957683957892) (lf 3260741) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 7822284257551779889168) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 792718755695558664) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 9445471637450629873684) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 9463472261) (lf 2007253) (lf 8781695104366632828964) (lf 9463472261)) (node (lf 10625756967207180632080) (lf 107212852977692) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1564827) (lf 8264961085922410414108) (lf 1564827) (lf 1564827)) (node (lf 6510272585) (lf 1044925283906158628) (lf 6510272585) (lf 6510272585))) (node (node (lf 24740957921293) (lf 1153061708849987774) (lf 8560226100085774745656) (lf 24740957921293)) (node (lf 26941055082509) (lf 14362001443) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943860034904130) (lf 123159530176596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589652176) (lf 1108013062084804712) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 79724190736521) (lf 3440925) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703087) (lf 1080987068958376032) (lf 7583703087) (lf 7583703087)) (node (lf 1044949476249747592) (lf 8855392017465150701620) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577781927) (lf 8560027917512914272268) (lf 16577781927) (lf 16577781927))) (node (node (lf 963853893275631750) (lf 3244369) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1499191) (lf 6346382606463792283672) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 738667312957390860) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946257) (lf 7674584207470803320854) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1543626759) (lf 16577880247) (lf 9445525690541763067942) (lf 1543626759)) (node (lf 1026915284114751620) (lf 954870333050617872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12685058205) (lf 105564659515436) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 1062940781927301158) (lf 1810643) (lf 1810643))) (node (node (lf 95118293082253) (lf 2105585) (lf 9445795923012080205892) (lf 95118293082253)) (node (lf 130304007577765) (lf 1008900885470511148) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 8264952087519248678956) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 6789140484234552836104) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3522857) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783057) (lf 8264843985735028801552) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551661581) (lf 7822338327135587500096) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 9076861010750892507148) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677893641) (lf 3539291) (lf 1677893641) (lf 1677893641)) (node (lf 101717107859607) (lf 131951596797976) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855446076609772716176) (lf 747682759824424974) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 70926083956785) (lf 7305658340891777351716) (lf 70926083956785) (lf 70926083956785))))) (node (node (node (node (lf 548883) (lf 141303419314385) (lf 8560118002699601379364) (lf 548883)) (node (lf 1286299) (lf 3309935) (lf 1286299) (lf 1286299)) (node (lf 4362543157) (lf 7896161310237346398232) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653364932) (lf 1098963531162615828) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 1140924421) (lf 17248886969) (lf 9002839867066505691184) (lf 1140924421)) (node (lf 3288653833) (lf 1008889885857701912) (lf 3288653833) (lf 3288653833)) (node (lf 8657575997) (lf 117659824472116) (lf 8657575997) (lf 8657575997)) (node (lf 1810645) (lf 1071957876786708536) (lf 1810645) (lf 1810645))) (node (node (lf 9731956875) (lf 3514795) (lf 9731956875) (lf 9731956875)) (node (lf 91277957880799342247591950) (lf 954868685058244672) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7047028807) (lf 8264952088618760306734) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 9002803816279254106120) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657349) (lf 3473723) (lf 86321931657349) (lf 86321931657349)) (node (lf 1482805) (lf 8264916043329066860560) (lf 1482805) (lf 1482805)) (node (lf 16040845521) (lf 9371954907919625748556) (lf 16040845521) (lf 16040845521)) (node (lf 15906480301) (lf 9076861011850404134926) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 7158066364012550996100) (lf 16309182643) (lf 8707755005684329529380) (lf 7158066364012550996100)) (node (lf 4362313753) (lf 3342711) (lf 4362313753) (lf 4362313753)) (node (lf 499763) (lf 123155772080156) (lf 499763) (lf 499763)) (node (lf 135804653068487) (lf 792723697592205339) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 900803498022609028) (lf 140753864720572) (lf 9445795912016963928112) (lf 900803498022609028)) (node (lf 10920940896786177097736) (lf 11678277678) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1153027620231119024) (lf 123158187999296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 794719) (lf 1062958374113345606) (lf 794719) (lf 794719))) (node (node (lf 5435957263) (lf 3260687) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651750) (lf 963886874261880867) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 9445795890026731372552) (lf 7449927719) (lf 7449927719))) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 8265042144118633463824) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 936833943771676680) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 8781442893991406600212) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 10000375941) (lf 16443547829) (lf 9003074047650059616292) (lf 10000375941)) (node (lf 1368227) (lf 10939924496) (lf 1368227) (lf 1368227)) (node (lf 855787295240175770) (lf 7896107269240841109532) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 5704851481) (lf 1098968479434702884) (lf 5704851481) (lf 5704851481))) (node (node (lf 80999653353768227677749252) (lf 70927023743073) (lf 9076861034940148318264) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 15033983072) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681115943859833552900) (lf 131955757547606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 1108015261108060268) (lf 876647) (lf 876647))) (node (node (lf 114910844559503) (lf 3244321) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288702993) (lf 6641512492847125954576) (lf 3288702993) (lf 3288702993)) (node (lf 15772262603) (lf 8855337975369133785142) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 6789149493632830849036) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 963870385950048390) (lf 3391829) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 65424767508503) (lf 7895909108658213191704) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 882790748511567884) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913457) (lf 9002749780780306956310) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 4764917767) (lf 16577781975) (lf 8707691956389057855526) (lf 4764917767)) (node (lf 3691372583) (lf 1008913528579162128) (lf 3691372583) (lf 3691372583)) (node (lf 1548445) (lf 123156845821996) (lf 1548445) (lf 1548445)) (node (lf 1827019) (lf 1153012774474874918) (lf 1827019) (lf 1827019))) (node (node (lf 112710479093893) (lf 17248952513) (lf 9076861042636729712710) (lf 112710479093893)) (node (lf 103915460010125) (lf 864786796906020910) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503794375) (lf 7822284272944942678060) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3457325) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607917) (lf 98965710602256) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871749) (lf 8265105220901695832128) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 6125057700878335901710) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1677893641) (lf 3195235) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418983) (lf 7895981166252251250712) (lf 135801968418983) (lf 135801968418983)) (node (lf 14295916691) (lf 891797947900542990) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279994892218925104) (lf 8781397866791225835556) (lf 111225898279994892218925104) (lf 111225898279994892218925104))))) (node (node (node (node (lf 1204357) (lf 9445818464107210014928) (lf 9076626836764408348708) (lf 1204357)) (node (lf 1946329101) (lf 3457393) (lf 1946329101) (lf 1946329101)) (node (lf 11511056563710617616408) (lf 8855401009271242670104) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9003002017000365523092) (lf 747680009770287126) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760533807327459983364) (lf 135256306679992) (lf 7674728336952530599984) (lf 79791760533807327459983364)) (node (lf 7046750217) (lf 774708756574732316) (lf 7046750217) (lf 7046750217)) (node (lf 8657575985) (lf 105565330604086) (lf 8657575985) (lf 8657575985)) (node (lf 1810589) (lf 1153022670079524920) (lf 1810589) (lf 1810589))) (node (node (lf 11745222795) (lf 3227913) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155303) (lf 1008913531800387648) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874309) (lf 7379562416274619760686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 8560117987306438590472) (lf 15906676933) (lf 15906676933))) (node (node (lf 117108257235077) (lf 3375425) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339638464533) (lf 7822203192758487072784) (lf 31339638464533) (lf 31339638464533)) (node (lf 14966907023) (lf 8855446079352376918102) (lf 14966907023) (lf 14966907023)) (node (lf 13503584177088541573222) (lf 6789140490831622602772) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 2483101701) (lf 1675403390463279156) (lf 9445624768634053771300) (lf 2483101701)) (node (lf 6510092317) (lf 3416479) (lf 6510092317) (lf 6510092317)) (node (lf 417835) (lf 7379472334386467536924) (lf 417835) (lf 417835)) (node (lf 999917328870719638) (lf 882795697320525860) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 5033287691) (lf 70927023792239) (lf 7305793459875714990136) (lf 5033287691)) (node (lf 11745468587) (lf 12886237248) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 8657838161) (lf 1062963871671484496) (lf 8657838161) (lf 8657838161))) (node (node (lf 44531361882121) (lf 3277077) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 1080980469741125716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035269) (lf 7527172400960118521908) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 6051198665889813790732) (lf 16040927463) (lf 16040927463))) (node (node (lf 10256777044238889312262) (lf 3342663) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996881045) (lf 7896125277042280857616) (lf 103915996881045) (lf 103915996881045)) (node (lf 62127843385361) (lf 1098963530357309448) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 8560172037099036901396) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221666949) (lf 13798732086116386390102) (lf 9445804912619148918820) (lf 13221666949)) (node (lf 3557138469) (lf 783715955024183312) (lf 3557138469) (lf 3557138469)) (node (lf 4094074925) (lf 8265060165114212745244) (lf 4094074925) (lf 4094074925)) (node (lf 1549291054145536024) (lf 1153011674963247140) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 86321394720907) (lf 1729453183866896480) (lf 7674737355146901635140) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 17047249022) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 139654083887216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942115) (lf 1108019659154571380) (lf 942115) (lf 942115))) (node (node (lf 114910844559497) (lf 3309861) (lf 114910844559497) (lf 114910844559497)) (node (lf 62125695672337) (lf 8264825971336519286800) (lf 62125695672337) (lf 62125695672337)) (node (lf 1679437) (lf 8855401025763917086774) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 7305793435686459179020) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 31337759301653) (lf 3227993) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424633159703) (lf 98966247473176) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206673) (lf 1062934733606715404) (lf 15101206673) (lf 15101206673)) (node (lf 70926084186217) (lf 9445561710542689075222) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 11208302727) (lf 140204310323415) (lf 7674737338654227218470) (lf 11208302727)) (node (lf 127005338427527) (lf 702645109250031640) (lf 127005338427527) (lf 127005338427527)) (node (lf 8523358271) (lf 100067235512366) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 936845489918836784) (lf 1663131) (lf 1663131))) (node (node (lf 7527046280383705464964) (lf 17248821441) (lf 8707908152260916215888) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 819754099167117364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503909063) (lf 8265042159511796252716) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 6789149491433807593480) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3440943) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564880044) (lf 112159850332176) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323533) (lf 7822338331533634011208) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 7305649321597894688782) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825410057) (lf 3260777) (lf 3825410057) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 7822239225953552613400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1098963530759962638) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 6789194542823244169252) (lf 132507192107185) (lf 132507192107185)))))) (node (node (node (node (node (lf 155653) (lf 141303419363505) (lf 8707655926492527198244) (lf 155653)) (node (lf 828746454143238280) (lf 3309933) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 8265006119719660945432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 828747553519894548) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 11208417415) (lf 16577896633) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 1035927981061849222) (lf 878307490654584856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575599) (lf 123156980039726) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 1107982275759226928) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961448974183116652550) (lf 3227907) (lf 9445795929609149972560) (lf 9961448974183116652550)) (node (lf 1433647) (lf 900819991971561526) (lf 1433647) (lf 1433647)) (node (lf 44535120453701) (lf 8855355984270085161004) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 9002758780282980319240) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840616371656237074) (lf 3359031) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3691421747) (lf 139647641436176) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 8855392028460266979400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 9076536752677232869390) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1335431) (lf 1990771) (lf 8707745998485074772004) (lf 1335431)) (node (lf 121506572181645) (lf 3309941) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526455) (lf 98966515908636) (lf 12953526455) (lf 12953526455)) (node (lf 7986667591) (lf 936833944711200790) (lf 7986667591) (lf 7986667591))) (node (node (lf 110510650499205) (lf 17248985325) (lf 8560181059691454447664) (lf 110510650499205)) (node (lf 7046897701) (lf 954852741669879836) (lf 7046897701) (lf 7046897701)) (node (lf 106115557171377) (lf 123157516910646) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321431) (lf 1062957274601717828) (lf 15101321431) (lf 15101321431))) (node (node (lf 1140973581) (lf 3244301) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 963880282359513160) (lf 131403519221903) (lf 131403519221903)) (node (lf 7047094345) (lf 9371846805035894243374) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 9445615746041636225032) (lf 1892455) (lf 1892455))) (node (node (lf 7822122132367603810436) (lf 3178821) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 7379517363785671557136) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065159822) (lf 698140414741495816) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194347) (lf 8707601874500905631764) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483200005) (lf 16443662549) (lf 9076734923155465437220) (lf 2483200005)) (node (lf 1297071878934036496) (lf 3473791) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1548443) (lf 7822230220953321111580) (lf 1548443) (lf 1548443)) (node (lf 6510272597) (lf 936838892849070116) (lf 6510272597) (lf 6510272597))) (node (node (lf 7453250302387237781643) (lf 141304358887615) (lf 7674737348549831868472) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 13423370312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 117661435084876) (lf 1728707) (lf 1728707)) (node (lf 140752589668572) (lf 1062977065811017832) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 5435957257) (lf 3326231) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688749) (lf 1080981571400237142) (lf 62125695688749) (lf 62125695688749)) (node (lf 936859236700815496) (lf 8265060178308352278580) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911047) (lf 7231862344203410636812) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 3490125) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 8855401004873196158992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716473473078755344) (lf 698140415009931276) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1974385) (lf 6789140491931134230550) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1543577607) (lf 113039213249465437307715638) (lf 8560081975002093977638) (lf 1543577607)) (node (lf 125905692565637) (lf 878307490117713936) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559197) (lf 95669054717996) (lf 12953559197) (lf 12953559197)) (node (lf 614427) (lf 891803996086911014) (lf 614427) (lf 614427))) (node (node (lf 86321394720901) (lf 17249067201) (lf 9445669822222513602628) (lf 86321394720901)) (node (lf 130303739125901) (lf 918828892922937388) (lf 130303739125901) (lf 130303739125901)) (node (lf 1630279) (lf 7379508371979579588652) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 6051207670890045292552) (lf 1876131) (lf 1876131))) (node (node (lf 936845489248256136) (lf 3309863) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783085) (lf 7084252365015470014480) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 8265042170506912530496) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 8560226075896518934540) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301641) (lf 3391835) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107957911) (lf 116558433779736) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085524113) (lf 698139315632504846) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926084153425) (lf 6494001601647080685604) (lf 70926084153425) (lf 70926084153425))))) (node (node (node (node (lf 155659) (lf 141303419347153) (lf 7231952429390097743908) (lf 155659)) (node (lf 101165338640520) (lf 3244399) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772813337) (lf 7822320290746845429784) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206597) (lf 1044920335634071572) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 1122313) (lf 17248985321) (lf 7305739412282139934768) (lf 1122313)) (node (lf 2617548809) (lf 954852741401444376) (lf 2617548809) (lf 2617548809)) (node (lf 17114325167) (lf 109963242962996) (lf 17114325167) (lf 17114325167)) (node (lf 1843421) (lf 936849887965347896) (lf 1843421) (lf 1843421))) (node (node (lf 1215997189231337478) (lf 3326211) (lf 9076897092324469669996) (lf 1215997189231337478)) (node (lf 61026049777679) (lf 1008906383028650038) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416071) (lf 8265105209906579554348) (lf 5436416071) (lf 5436416071)) (node (lf 7852564517) (lf 7305703361494888349704) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 7527046280379342618640) (lf 12282388627) (lf 12282388627)) (node (lf 14027415751) (lf 8265096220299510841420) (lf 14027415751) (lf 14027415751)) (node (lf 132507057627309) (lf 7305793436785970806798) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1597579) (lf 16443662515) (lf 9445615761434799013924) (lf 1597579)) (node (lf 990895282651873420) (lf 3252619) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416622745) (lf 112160655638556) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 1098963531296833558) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 900799099506311300) (lf 15906611389) (lf 9003056039848619868208) (lf 900799099506311300)) (node (lf 7046832137) (lf 1080971123422527516) (lf 7046832137) (lf 7046832137)) (node (lf 9445602264933595545776) (lf 112163071557696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587351) (lf 1153029267149291588) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854089) (lf 3162383) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458746023) (lf 954875284275494988) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135754491495030974873608) (lf 8855401021365870575662) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 9445669789237164769288) (lf 7047274535) (lf 7047274535))) (node (node (lf 7822230220957885309060) (lf 3293509) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 8265006115321614434320) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 828747552714588168) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192058031) (lf 6494001592850987663380) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 10000343173) (lf 2007221) (lf 9003056033251550101540) (lf 10000343173)) (node (lf 303139) (lf 734172510832263184) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 7379562406379015110684) (lf 1466539) (lf 1466539)) (node (lf 6510272537) (lf 1044925281758674980) (lf 6510272537) (lf 6510272537))) (node (node (lf 42333143965709) (lf 1153061708313116862) (lf 9445669815625443835960) (lf 42333143965709)) (node (lf 59926672416805) (lf 14362632278) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926090784102505085681668) (lf 131955623329876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1071986464089030764) (lf 843877) (lf 843877))) (node (node (lf 97316511015053) (lf 3473693) (lf 97316511015053) (lf 97316511015053)) (node (lf 62126769446959) (lf 1144037461594194016) (lf 62126769446959) (lf 62126769446959)) (node (lf 1044949476249731208) (lf 8855446060660679245876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15503777959) (lf 8707601870102859120652) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870386017198226) (lf 3260753) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 31339772796951) (lf 7084252369413516525592) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206733) (lf 747682759690207244) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946225) (lf 8560027923010472411158) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 2617368583) (lf 17114783975) (lf 7231952430489609371686) (lf 2617368583)) (node (lf 1026919682161262724) (lf 963849490866135056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548469) (lf 109962706092076) (lf 1548469) (lf 1548469)) (node (lf 1810635) (lf 1071947981182058534) (lf 1810635) (lf 1810635))) (node (node (lf 112710479126669) (lf 2105569) (lf 8560226107782356140102) (lf 112710479126669)) (node (lf 103915728511117) (lf 1008913530458210348) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821732469624815622) (lf 7527091331768779194412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 7231862342004387381256) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3375405) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 8855139796094808195088) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827885064449117683724) (lf 8265060184905422045248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 9445795892225754628108) (lf 16040943787) (lf 16040943787))) (node (node (lf 3825410069) (lf 3318163) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669479) (lf 139648178307096) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 792718756098211854) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991999184944) (lf 7674593222366639472676) (lf 111225898279995991999184944) (lf 111225898279995991999184944))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419314353) (lf 8707691955289546227748) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 3342703) (lf 1269907) (lf 1269907)) (node (lf 35737953542169) (lf 8265096191712208519192) (lf 35737953542169) (lf 35737953542169)) (node (lf 990909030104334484) (lf 1107970730417373204) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1677860873) (lf 140753999134952) (lf 9076626843361478115376) (lf 1677860873)) (node (lf 7046832167) (lf 1008913529116033048) (lf 7046832167) (lf 7046832167)) (node (lf 4362543153) (lf 123157382692916) (lf 4362543153) (lf 4362543153)) (node (lf 14832803997) (lf 1098979474550980664) (lf 14832803997) (lf 14832803997))) (node (node (lf 96216999387271) (lf 3547567) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122169870) (lf 954870336271843392) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899528713) (lf 7084369475098456277038) (lf 4899528713) (lf 4899528713)) (node (lf 15638241477) (lf 9445525674049088651272) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516339658901) (lf 3506491) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638579237) (lf 9371720687753653223440) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040730767) (lf 8265105231896812109908) (lf 16040730767) (lf 16040730767)) (node (lf 8855504637150434525356) (lf 6051207677487115059220) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1089541) (lf 1108019665060905138) (lf 8781541981979301953572) (lf 1089541)) (node (lf 6509797401) (lf 3449251) (lf 6509797401) (lf 6509797401)) (node (lf 499755) (lf 131951865233436) (lf 499755) (lf 499755)) (node (lf 122609976533143) (lf 792723704772952100) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1138699) (lf 140753327849660) (lf 9445804919216218685488) (lf 1138699)) (node (lf 10920940896786848202760) (lf 13087653934) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1153027620096901296) (lf 131954281152576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8657838161) (lf 1071965573368102982) (lf 8657838161) (lf 8657838161))) (node (node (lf 44533509398543) (lf 3326223) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781442908838841073806) (lf 963886881576763476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035271) (lf 7379562419573154644020) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 9445804897225986129928) (lf 7986798663) (lf 7986798663))) (node (node (lf 10256632912558071889926) (lf 3227975) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 8855337954478412857360) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1044920334828765192) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 9445525680646158417940) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 11074117765) (lf 16443416757) (lf 9076861023945032040484) (lf 11074117765)) (node (lf 1400995) (lf 9664225296) (lf 1400995) (lf 1400995)) (node (lf 4362575925) (lf 8265042150715703230492) (lf 4362575925) (lf 4362575925)) (node (lf 6510157849) (lf 1107975676205760539) (lf 6510157849) (lf 6510157849))) (node (node (lf 81000833945388945089052676) (lf 70927023743041) (lf 9445795916415010439224) (lf 81000833945388945089052676)) (node (lf 90671650296583557193433100) (lf 16107462768) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713432342661) (lf 139652339056726) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 1108015258960576620) (lf 942183) (lf 942183))) (node (node (lf 97316510998665) (lf 3277089) (lf 97316510998665) (lf 97316510998665)) (node (lf 7583703085) (lf 7084234350616960499728) (lf 7583703085) (lf 7583703085)) (node (lf 13758980235) (lf 9371846809433940754486) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 6789194529629104635916) (lf 16175145191) (lf 16175145191))) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 8264843990133075312664) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948553) (lf 891797947766325260) (lf 16174948553) (lf 16174948553)) (node (lf 70926084202577) (lf 9076536757075279380502) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 4765048839) (lf 16577781943) (lf 9445561719338782097446) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 1080971122617221136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 131952938975276) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 828759098861748272) (lf 1826971) (lf 1826971))) (node (node (lf 112711552966797) (lf 17248821441) (lf 9445795924111591833670) (lf 112711552966797)) (node (lf 130303739076749) (lf 900815593925050414) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490512007) (lf 8265006130714777223212) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3506477) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 100065222246416) (lf 132503030833297) (lf 132503030833297)) (node (lf 112713566560397) (lf 8855401031261475225664) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 6493992582353198022670) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3825410069) (lf 3178857) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 8855211858086892765208) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309215443) (lf 1044920335231418382) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 9002758795676143108132) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1335429) (lf 8892402629997261095088) (lf 9445561718239270469668) (lf 1335429)) (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719541) (lf 8855446045267516456984) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653250196) (lf 792718756635082774) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 84122371432583) (lf 140753999036600) (lf 8560172052492199690288) (lf 84122371432583)) (node (lf 3825606693) (lf 878296495806578716) (lf 3825606693) (lf 3825606693)) (node (lf 96718788228421268288241712) (lf 109963377180726) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826911) (lf 1153022668267544632) (lf 1826911) (lf 1826911))) (node (node (lf 11745222791) (lf 3260681) (lf 11745222791) (lf 11745222791)) (node (lf 97318524477583) (lf 1080969474624847936) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535120437257) (lf 7527136368864564609070) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 9445561702846107680776) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136316053) (lf 3408193) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325255864357) (lf 8264925050528321617936) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040648847) (lf 9371954913417183887446) (lf 16040648847) (lf 16040648847)) (node (lf 110621361578709332567834670) (lf 7231862348601457147924) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 4630585349) (lf 13724904574675183108148) (lf 8560226089090658467876) (lf 4630585349)) (node (lf 4362280977) (lf 3359103) (lf 4362280977) (lf 4362280977)) (node (lf 94905178124558540946620442) (lf 7527046286976412385308) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951382) (lf 891802890870751259) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 9597722763) (lf 115457138711704186634747966) (lf 7674728341350577111096) (lf 9597722763)) (node (lf 11611234443) (lf 13087801408) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 117661166649416) (lf 614467) (lf 614467)) (node (lf 141302345490641) (lf 1071971070926241872) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 3288473613) (lf 3326229) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1080980471888609364) (lf 1450033) (lf 1450033)) (node (lf 114912455598217) (lf 7822320306140008218676) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 6051207673089068548108) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 3539273) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 8265060158517142978576) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192721) (lf 1107970729612066824) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 8560181044298291658772) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221798021) (lf 13798732086116386390070) (lf 9445831934216913190948) (lf 13221798021)) (node (lf 3557072901) (lf 878297594512916496) (lf 3557072901) (lf 3557072901)) (node (lf 4094074909) (lf 7896161312436369653788) (lf 4094074909) (lf 4094074909)) (node (lf 1549291054011318296) (lf 792724804284579878) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 95117487743115) (lf 2105599) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 783720904101576748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7822338331541218279556) (lf 7084333445201925619756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 6051162634893771505672) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 792713258540826760) (lf 3326245) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362477585) (lf 85771570872336) (lf 4362477585) (lf 4362477585)) (node (lf 44535388921925) (lf 9371909859828724056118) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638241481) (lf 8560172032700990390284) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910037) (lf 3277145) (lf 1677910037) (lf 1677910037)) (node (lf 93694038668630720082395158) (lf 100065759117336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948497) (lf 1071941932861472780) (lf 16174948497) (lf 16174948497)) (node (lf 62129722695761) (lf 7305793441184017317910) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13355786375) (lf 140204310192311) (lf 8560181054193896308774) (lf 13355786375)) (node (lf 127005875298439) (lf 10939990040) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228309039) (lf 105564793733166) (lf 4228309039) (lf 4228309039)) (node (lf 999920077649821850) (lf 1044931880975925296) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7527046286980976582794) (lf 3162371) (lf 8781695128555888640080) (lf 7527046286980976582794)) (node (lf 8707655931444491223180) (lf 864790095440904244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430036103) (lf 8855337969871575646252) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 7231871349203642138632) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3457327) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 116557896908816) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130306960629957) (lf 8265060189303468556360) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873069) (lf 7674584203072756809742) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84122774184073) (lf 3309929) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 7896026202248525037592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933445) (lf 698140415546802196) (lf 5704933445) (lf 5704933445)) (node (lf 141303419363561) (lf 7231916400593078714404) (lf 141303419363561) (lf 141303419363561)))))) (node (node (node (node (node (lf 90119) (lf 141303419347177) (lf 9002803831672416895012) (lf 90119)) (node (lf 84122707067016) (lf 3342701) (lf 84122707067016) (lf 84122707067016)) (node (lf 1515577) (lf 8855301930079440338968) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 882790749048438804) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 13355901063) (lf 17249001705) (lf 9445804913718660546598) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 900809545872900120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341567) (lf 139649654702126) (lf 17114341567) (lf 17114341567)) (node (lf 6241755165) (lf 1153018272033013808) (lf 6241755165) (lf 6241755165))) (node (node (lf 1215980696489771014) (lf 3260675) (lf 9445831958406169002064) (lf 1215980696489771014)) (node (lf 26941189316623) (lf 900819985864613942) (lf 26941189316623) (lf 26941189316623)) (node (lf 4899528773) (lf 7896161321232462676012) (lf 4899528773) (lf 4899528773)) (node (lf 7315693637) (lf 9445480638052814864392) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840614172431630340) (lf 3408183) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 6420241635954756255760) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 8265105225299742343240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823949) (lf 9445471634152094990350) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 1597575) (lf 7986913395) (lf 8781532974780047196196) (lf 1597575)) (node (lf 846763051944411276) (lf 3342709) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639129) (lf 100066027552796) (lf 12416639129) (lf 12416639129)) (node (lf 5839052823) (lf 1044920335768289302) (lf 5839052823) (lf 5839052823))) (node (node (lf 110511187370117) (lf 17248985277) (lf 9445624775231123537968) (lf 110511187370117)) (node (lf 7046733833) (lf 954870333855924252) (lf 7046733833) (lf 7046733833)) (node (lf 141300197728433) (lf 131953610063926) (lf 141300197728433) (lf 141300197728433)) (node (lf 1843423) (lf 1071964473856475204) (lf 1843423) (lf 1843423))) (node (node (lf 26939175854093) (lf 3260685) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 963880284506996808) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416009) (lf 7822338317239982850094) (lf 5436416009) (lf 5436416009)) (node (lf 7449944167) (lf 7674737322161552801800) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230220957885309074) (lf 3195205) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 7527091316375616405520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065127054) (lf 738675560167014408) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192090799) (lf 9002749779680795328532) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4630683653) (lf 16443662517) (lf 9445669804630327558180) (lf 4630683653)) (node (lf 1297089471120080912) (lf 3539327) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1564851) (lf 8264952078723155656732) (lf 1564851) (lf 1564851)) (node (lf 5839167561) (lf 936838890701586468) (lf 5839167561) (lf 5839167561))) (node (node (lf 1155085) (lf 1153061708850118878) (lf 8560181064089500958776) (lf 1155085)) (node (lf 1417261) (lf 13691805772) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 1071984265065775208) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 44533509398537) (lf 3375389) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477615) (lf 1144031966183538774) (lf 4362477615) (lf 4362477615)) (node (lf 8560226109437932765320) (lf 7896161325630509187124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 7305649320498383061004) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782145159) (lf 3178833) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857884217955877012) (lf 9371909838938003128336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078722576) (lf 738667307118845964) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856946281) (lf 7231862349700968775702) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2617319431) (lf 17114783987) (lf 8781442903887011250214) (lf 2617319431)) (node (lf 810742502000967812) (lf 900799095143424016) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581245) (lf 98967589650476) (lf 1581245) (lf 1581245)) (node (lf 104576584825608356753915930) (lf 936839992360697894) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743109) (lf 141304358904001) (lf 9445777908613570691140) (lf 95117487743109)) (node (lf 103915728511141) (lf 918841537910636588) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027736550504451858498) (lf 7822230229749414133804) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351))) (node (node (lf 936845489248239752) (lf 3326247) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524526737) (lf 7526974222785304559632) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535388872717) (lf 8855337980866691924032) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 8707800028486463782924) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910025) (lf 3440987) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091751) (lf 117657945423896) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178546321) (lf 698140415144149006) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926084153393) (lf 6789149506826970382372) (lf 70926084153393) (lf 70926084153393))))) (node (node (node (node (lf 286731) (lf 141303419347121) (lf 7305739405685070168100) (lf 286731)) (node (lf 101165338624136) (lf 3260783) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362543159) (lf 7896107267041817853976) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 1062934734143586324) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1140924423) (lf 17248985273) (lf 7674674293757002055728) (lf 1140924423)) (node (lf 7046750245) (lf 954870333587488792) (lf 7046750245) (lf 7046750245)) (node (lf 1144019871287656622) (lf 112162266251316) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101304989) (lf 1044936279022436408) (lf 15101304989) (lf 15101304989))) (node (node (lf 1215997189164187654) (lf 3350935) (lf 9445831973799331790956) (lf 1215997189164187654)) (node (lf 91276186993368266130636814) (lf 900825489529700416) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729796874311) (lf 8855446056262632734764) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 7674638242969750470664) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 16308953267) (lf 7822194185559232315408) (lf 16308953267) (lf 16308953267)) (node (lf 16040730823) (lf 8855392030659290234956) (lf 16040730823) (lf 16040730823)) (node (lf 15906676941) (lf 8560172033800502018062) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335443) (lf 16577880275) (lf 7674737337554715590692) (lf 1335443)) (node (lf 8117414155484147122316) (lf 3277175) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526425) (lf 116558702215196) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164807) (lf 1107970730551590934) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 900803497552822404) (lf 140753864851676) (lf 9445777897618454413360) (lf 900803497552822404)) (node (lf 7046897673) (lf 11544059948) (lf 7046897673) (lf 7046897673)) (node (lf 1153027620231151800) (lf 116561118134336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2089183) (lf 936857584546742342) (lf 2089183) (lf 2089183))) (node (node (lf 44531361898505) (lf 3211535) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 1008918479804039244) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614661) (lf 9371954891426951331886) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 9445777875628221857800) (lf 7986864231) (lf 7986864231))) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 7822320286348798918672) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418185) (lf 882790748243132424) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114734831) (lf 6789194534027151147028) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 11074084997) (lf 16443416757) (lf 9076843009546522525732) (lf 11074084997)) (node (lf 319523) (lf 878287698908119056) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 8265006121918684200988) (lf 1466523) (lf 1466523)) (node (lf 6510256201) (lf 1062939682415673380) (lf 6510256201) (lf 6510256201))) (node (node (lf 42334217707533) (lf 1148553160883421374) (lf 9445777902016500924472) (lf 42334217707533)) (node (lf 33538393350157) (lf 14362894422) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1099008061853302892) (lf 876645) (lf 876645))) (node (node (lf 97316511015049) (lf 3490077) (lf 97316511015049) (lf 97316511015049)) (node (lf 62125695688721) (lf 5756068777307456864272) (lf 62125695688721) (lf 62125695688721)) (node (lf 12175328511995280900106) (lf 8265006136212335362102) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908841) (lf 8781388846397831544844) (lf 1908841) (lf 1908841))) (node (node (lf 7896026202252887867526) (lf 3293521) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 7379400274593406222360) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 792718755963994124) (lf 16174948557) (lf 16174948557)) (node (lf 70926084202601) (lf 8707601875600417259542) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4764852231) (lf 17114783959) (lf 7674674288259443916838) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 963877532305375248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 116559775957036) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 1098969578946330662) (lf 1810587) (lf 1810587))) (node (node (lf 112711552868493) (lf 2105537) (lf 9445669823322025230406) (lf 112711552868493)) (node (lf 130304812916909) (lf 1080958479508570156) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736550504384708614) (lf 8264961094718503436332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 7305649318299359805448) (lf 1990891) (lf 1990891))) (node (node (lf 12013707411) (lf 3391789) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849681) (lf 94567664025616) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939109294114947084) (lf 8265096213702441074752) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 6051198666989325418510) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 204821) (lf 3514795) (lf 204821) (lf 204821)) (node (lf 135802102669463) (lf 7084324427007554584600) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 828747553117241358) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279995991998988336) (lf 8560036937906308562980) (lf 111225898279995991998988336) (lf 111225898279995991998988336))))) (node (node (node (node (lf 1106053) (lf 132506789224625) (lf 8781478931584518651940) (lf 1106053)) (node (lf 1269899) (lf 3375473) (lf 1269899) (lf 1269899)) (node (lf 3825639449) (lf 8855392002071987912728) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364884) (lf 738675561106538518) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 4899086345) (lf 1153056760913526968) (lf 9445561724836340236336) (lf 4899086345)) (node (lf 3825524745) (lf 10940022812) (lf 3825524745) (lf 3825524745)) (node (lf 70922862534705) (lf 131953475846196) (lf 70922862534705) (lf 70922862534705)) (node (lf 1810637) (lf 1107986673805738040) (lf 1810637) (lf 1810637))) (node (node (lf 9731956871) (lf 3178761) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943850287122137102) (lf 963877535526600768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259986953) (lf 7896026214343152943150) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 7231952413996934955016) (lf 15638241445) (lf 15638241445))) (node (node (lf 117108525703317) (lf 3522875) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579221) (lf 7084333429808762830864) (lf 31339638579221) (lf 31339638579221)) (node (lf 13624729743) (lf 8855446078252865290324) (lf 13624729743) (lf 13624729743)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 2007157) (lf 9002902910864219226148) (lf 872488965)) (node (lf 4362313745) (lf 3187075) (lf 4362313745) (lf 4362313745)) (node (lf 516147) (lf 139648446742556) (lf 516147) (lf 516147)) (node (lf 135804116066455) (lf 792723702625468452) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1006739467) (lf 134156258083004) (lf 9445831940813982957616) (lf 1006739467)) (node (lf 1400875) (lf 12080930868) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 139650862661696) (lf 1597507) (lf 1597507)) (node (lf 794705) (lf 1098987171132375110) (lf 794705) (lf 794705))) (node (node (lf 1140957193) (lf 3178773) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651726) (lf 1008922875703066708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614601) (lf 7822284277342989189172) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 9445831918823750402056) (lf 7986798631) (lf 7986798631))) (node (node (lf 10256777027746147745798) (lf 3260743) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 9371846788543219826704) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 1062934733338279944) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485231) (lf 9445561709443177447444) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 13221601413) (lf 2023543) (lf 9445795905419894161444) (lf 13221601413)) (node (lf 1466531) (lf 13087408144) (lf 1466531) (lf 1466531)) (node (lf 4362575917) (lf 8855337961075482624028) (lf 4362575917) (lf 4362575917)) (node (lf 1549291054145634376) (lf 1107975678689460260) (lf 1549291054145634376) (lf 1549291054145634376))) (node (node (lf 81000834017446539126980612) (lf 70927023611969) (lf 9445804923614265196600) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 16107724912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125908377215173) (lf 131956428636256) (lf 125908377215173) (lf 125908377215173)) (node (lf 843811) (lf 1099009161364930670) (lf 843811) (lf 843811))) (node (node (lf 114908697043081) (lf 3178789) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416605713) (lf 7379382255796850196496) (lf 35737416605713) (lf 35737416605713)) (node (lf 1925323) (lf 8265060179407863906358) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 8781478918390379118604) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910037) (lf 3178841) (lf 1677910037) (lf 1677910037)) (node (lf 65424633258023) (lf 94568200896536) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027399313) (lf 936833944040112140) (lf 14027399313) (lf 14027399313)) (node (lf 70926084202545) (lf 9445471638550141501462) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 9597689991) (lf 16577650871) (lf 7305793449980110340134) (lf 9597689991)) (node (lf 100617059360903) (lf 1144003925214478352) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592311) (lf 139649520484396) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 882802294390292528) (lf 1728715) (lf 1728715))) (node (node (lf 6346382602072256233604) (lf 17248952545) (lf 9445804931310846591046) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 954870335063883822) (lf 130304812884109) (lf 130304812884109)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990819) (lf 9445471630853560107016) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3359023) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 105562780467216) (lf 132504104607889) (lf 132504104607889)) (node (lf 130306155323589) (lf 8855446067257749012544) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 6789140487533087719438) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 204809) (lf 3211625) (lf 204809) (lf 204809)) (node (lf 135802505322663) (lf 7379508360984463310872) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 1062934733740933134) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 9076545771971115532324) (lf 141303419363565) (lf 141303419363565))))) (node (node (node (node (lf 1597573) (lf 9445818464107209818288) (lf 7305793448880598712356) (lf 1597573)) (node (lf 6241361941) (lf 3178869) (lf 6241361941) (lf 6241361941)) (node (lf 101717107974297) (lf 9372026936926361485336) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761367) (lf 828747553654112278) (lf 1761367) (lf 1761367))) (node (node (lf 110510650499207) (lf 140753864818872) (lf 8707746005082144538672) (lf 110510650499207)) (node (lf 3288637449) (lf 878297595318222876) (lf 3288637449) (lf 3288637449)) (node (lf 106115691389105) (lf 112162400469046) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 891820488761327684) (lf 6510338135) (lf 6510338135))) (node (node (lf 783705509597364358) (lf 3326217) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403519221927) (lf 918844280247222307) (lf 131403519221927) (lf 131403519221927)) (node (lf 7047028805) (lf 8265006131814288850990) (lf 7047028805) (lf 7047028805)) (node (lf 16443547845) (lf 7305793433487435923464) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3473729) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 8855220860888101011472) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065159878) (lf 698134917183275016) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503521126143666995246) (lf 7305649324896429572116) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1409392645) (lf 2007283) (lf 8707800041680603316260) (lf 1409392645)) (node (lf 6509764625) (lf 3383707) (lf 6509764625) (lf 6509764625)) (node (lf 1564861) (lf 7822194192156302082076) (lf 1564861) (lf 1564861)) (node (lf 1108003719927611542) (lf 891802896575283236) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 11476770955) (lf 115457138711704186634616894) (lf 8560172056890246201400) (lf 11476770955)) (node (lf 15772000427) (lf 13422362659) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 1098992668690514000) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5435957261) (lf 3162391) (lf 5435957261) (lf 5435957261)) (node (lf 3288719405) (lf 1144030866671910996) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 8265042163909842763828) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 6125057699778824273932) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 3162443) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 8855355968876922372112) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755400) (lf 1153006725885853704) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 9076861015148939018260) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7231862348606289805445) (lf 13798732086116386258998) (lf 6789194543922755797030) (lf 7231862348606289805445)) (node (lf 6778429477) (lf 810737552788455440) (lf 6778429477) (lf 6778429477)) (node (lf 4094009373) (lf 8265096193911231774748) (lf 4094009373) (lf 4094009373)) (node (lf 761931) (lf 792724802137096230) (lf 761931) (lf 761931))) (node (node (lf 112709673787531) (lf 17249067249) (lf 9445624786226239815748) (lf 112709673787531)) (node (lf 90673421238059478307602444) (lf 878297596391964716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 7527055302971760164908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 9445363544462503018504) (lf 1892581) (lf 1892581))) (node (node (lf 936828446616682632) (lf 3162407) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 7583834161) (lf 6346382602065745772560) (lf 7583834161) (lf 7583834161)) (node (lf 44535388921869) (lf 9371954895824997842998) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145161) (lf 8707745985290935238668) (lf 16175145161) (lf 16175145161))) (node (node (lf 1677910025) (lf 3293529) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407855654) (lf 105563317338136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 1098963530625744908) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084186193) (lf 8560172038198548529174) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 10134610055) (lf 9372058511608756486326) (lf 9445624769733565399078) (lf 10134610055)) (node (lf 819750800901554310) (lf 13087473688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341879) (lf 109962840309806) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 1062946279485440048) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046286980775231620) (lf 3187075) (lf 9445777915210640457808) (lf 7527046286980775231620)) (node (lf 8707709976289488486540) (lf 963877534721294388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15503777927) (lf 7822338316140471222316) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 7305658325498614562824) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 3391797) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080969475564880016) (lf 117657408552976) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 130305886822541) (lf 8855355999663247949896) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 8560027918612425900046) (lf 15906726093) (lf 15906726093))) (node (node (lf 101715094462613) (lf 3178861) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 7527136356769936703512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852433477) (lf 738675560972320788) (lf 7852433477) (lf 7852433477)) (node (lf 132507192074449) (lf 7305703376888051138596) (lf 132507192074449) (lf 132507192074449)))))))
set_option maxRecDepth 524288 in
private def p39463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ba933c2992021498e09585171efa020c817507ba07e048403092631de201f403c807b00ee40bc7e58fed20f63df425d813120020a64808862709da26e44f6896513fa1d4c3ed92670952411a933c24f0f8a1f6c1bf9047060a09d4932c3db11124112931c12b1efa020414d8fec85c70bb41718452a4c3454c4d946ef8dde1f0a92fc2f101f6156c2bf9021007a133a92ec01700421bf481f870105e240842bf80faa4b747044fa525987de411292bc4b90e1649562ff84d0a39b17fc8214641898214cc8e6463f8c7e19c4320525381121d3429984c10a02094c92981c522a1494e722924ea4a317bc31e524f8d560144129863d015a19dc2fb85ef023200cc26e82c101be0312926c1191ef9492e0068106a49318042685245a47e49140dc49f1897e27c2923c4bb09da06dc922d231136d490e0f392418c4e303a91fc7350c5613b291ec079015d100e3a4807d0a0110062008447080548ee025814b240148e603581b6a46f01ac05b801492c3258491aca2d126148ce00d8017039148c650889428793176c43e43c5879211041e2522f8d5613c431c522d8d1248ae35286c2a2a302248a85229832e1a5430b52278bb2489635386c6a4471b7442d89f3147228aa910c6af0f5e231a8b1c48d22c5074602580ab004203ea0e6c1d1004607328ccc8712331487e128805504cd48762a885a0a43705b40d145e38bc623dc36452198d121b0a4b9ca1d12e5030e2d3859f0186047a90bc72304dd4856305867ca4271d9c3e15211817a03da8f8d1f110f9483e47686c8a41b12241fd520b82da072a904c6df0dc21f0a8ffc8fb0d91448618a88a1224125be8ff896ea0f71cac396907aa40f05b40d45205817a047a901c6ab0cf9480605e80faa3ff28ec52051fd97d608fc66b42878e960a1a8fdc6690cda167a8f8c4bf0d121a2c27146cba35a47c2364c6cb0cd21b228fcca47087a268c4cb51f787c247d65218989946a26228f9c4bf0e3e138c34a8611222d47c65f48231186508f611e91f104862f7a8f8cbe9047b08fc11e8cb2a357084c1164bcda356090c11f8239179947be8f7823d046e2f228f7cbdf046230a28f6c0bd01f147ae10b821301f147a62f88834a3cf28e451051e584aa0af401951e38e72231625d84ea86470c8c46287c2a3c3016c30b51df8cea16828eec4bb00ea13b2511ca111445476e1c38452a3b3094c3a386f89217259448589b909dd475e3a3807b0505475651c8918939f27b44e751d3a382271a8e8c9b1239f28dc48b51cd80a21382417c6f9105e19f28e5c05b09c1472651b88fca38f11e424e51c58972133a8e1c4bb09cd470651b89b0a37f19bc33d8582a37b01dc03e85a0a37702048dcc0890b4146de25c87010a36133a5e8c21b17a146d60f78601182946c62a8858290fb1a9c361485190aa22ca080c16d034903f607e801902012116356887d11951aa642888450df1197e24386a911d2232c3a184670d1a22d43b381ac8ae31aa48d8456d8ada197c2b851b38d26212c45b51b191d246be24388cca35b08fc11c8bc8a35746ac5ea8237180946ae118823d189d46a634b88b4a34f155c35787b5119a11243b741ad916622d441587190df1069e0d3801b035912d6128804f0e420edc13644b3896a10fc25940b38166005c05851a580f202c2481c05b09b9240600a8903120145d643388cb0ce220d289fc365227d0006005800122e9468e24688cea3431c5426d519f8e2e1d828ced1731239466e12983eb0509466624588c8a32f0ffc31e83870bde06aa8cac7410509464e1298741050546461c78452a31f1a442c3518d898214d439f8500921324244ee8658a31705b40e7498b9422262a8c4c4bf04a2017401951878bf6196249cca391271282651b8a08a30b242c5124df99bf219f28c1c72300ba137a8c0c9ed135945fe40b837ea28f18040048001228d257630f8658921f243c4ae517d921e24f28bdc03322f3085c062517786360c6422951478cb2451c4ec8a39019a24e40c151758cb2450c2685173942227728b6c25322d945c634585510b9a160a8b7c5910b1e0cda8b6c2850e821d342a4516b8e960a128b4c16d0391459e237822a833f15540624191833e0644019419b831e066c01951659cf6164473c422b8d2a08aa8a6c2132299458e35787c111994586129874d050d457e23284b0a2bb26a48adca2d1249456623384b0a297084c8a5515793564556508893a940328b450051539472269a8a8c74d0509453e51d896e947b084c51e514d8d32452e232822ca2931a5c2c451478016000426691458cb2450e4d38a3913b103d634c80f4947b1a6c51e5141934e28e44fb4a3d88e608b250bca170fdd286e15d8332942f28f451f8a169223244450d513f88c612aa89ec429223144ee226833aa273095412b8452a26f0aec17f513588e21e4c45b494994762522899c99d12ff28ec4bf51318986131433e512f870e44b615d846908a544ae6158be1191a44a62358195222d449e11b8b78a24b08b4114846b0351448e0ce820e93e31c7c270495f946e257a4d0ca47093a245648a89a091ff23fc4f886dca243230488fca4512fb28744be4977947e25da88ec5ef0c2d446e51f8a3ca233118425540f5842603d4237822c9227244c4a7422b8426065c1155117842608aa88ac76f08a219f2889c5570b3d) (ReplayFast.packedGroup 6 0x49640e75289a4c2495a943c04302d6180410d8182a4e701bc25d862709da491c4da800d145a24c4082526d897e13820f6c04d03da3e82926c8c51aa3042491a89b4976f1a541144a29934e28e403a928687d3011c300816b09a206e44d2808f946e24fa007d03d001e0fa439f808f0df649cc44890430e0a1c2c81f90210a6249b47a48139251240021f4c1f7205e01a494f927287cb0a5c7f6432b897e015c926409393722edc430408fa526025404992731122410c047929f205e222c82288930e7e0cac80092a11fda1cdc823812107ca1b2409586b91efa28a41398d510c3e0fa26a8c6b9104e4a344ec89df147227b44d38a3124ae216c81088bb0a6241041928d2287d31cfc2609045104e0fa42804a29911641144489043104e35441f4c531230a40821f2c88b208a224482192a11fda1cdc39f84c11c8a0f2c2128a290c3e18a42808fcb0ebe0fa41f282e307014a8639f8253233649a41428fcb20820f2c314872f14510cae8229047012a0d74149812d1fda3df41298283050a0cac1978427084a232482088bb18114a7e44590451126411c9358625136228dc4eb928ca4e7404414b82a91fda49cc80052558aa21692514c82710c228ac5148a39146e269c4eb9254a513202c3b05255a4aa495c944529d9efa048c7a4527587a20f3c93a9044a537269c3008a3913b2197294cc7650ee94a5e1dc81a6a52b3e840b581b8a52704dc7a45291863a464a941c6eb0dda00ca939d193063a04ac7be526d89821c4402b8531249b15fc26f485d8e621e7a3ced04109d71cc4462400fa07a003c36686d10df649cc82284eb207e217480888931122493482390431fda1c2c03390210f3a1cfc39d902f208249ac31288bb25051e7614990011016019c3b08531205e49ac31289b9136226d44f68a37145a28c448b893110c2216c1e5827307b622e445d8fcb20821d9c93644eba4e61c14821889120220a5c7f687410f3a13ac8175273910649cc8218705207d4a3e0fb928d8d72196a945c68d07914a0e4dc8bb710b520ee43386f887ef01a493543f387e60fdc229400fa07a003c388927310ba40444489043249a3fb403382932002202c9419021107640bc39f92858a621d8241dc00f24e64114388885d202249347f6873700ce224482188271126411c9358625107626e439d89ed208228c445d885aa50700f49429256a4db1f0c1928f7d0212000c04d81d503e649b2926c891208641141298741050a466c1e584271f96079c93b902f0982493481085310a02472c3559251181949360f38065249949de0f387352505217693990450e220a5c1548fed2002094c3a08285050649a440583cb060a0c7482087611efa1cbc03181fb09d640bc2989021007a026c48c891f147226644d38a151466495c821888d208e22ec42e86d90f4549ce388873d1116404414b82a903f613ac7f69001205e094c14283f9101649cc7e58761134e01942988a392042246401e809a90cb1cd425d923f0c5626e44328bb793da28c250fc2530509003e93b873f251641140078fed0e6e0a5c14990112002224c44890472086209c8c290210a621c543b08a1f244220041399041176e22ec6925185807a17fc92b8839151346144d64a1f904e130428091cb0c3e02fe41c8861143e28dc514400fa4ee4a2c822873f098240fc129828505060f2c244879d202222448cd842707c6410c7e5882700ca18a40f380bf204214c438a87611512003a3cec73f04a60a0c1829045055207ec8009269063a41047be80630f3a40842988715176d1e763978765007a026c48c891f147226644d38a1524ae410c44690470f9222ec3ce4bb7a082411439f84c10a021d84355881506de468c82388bb176d4a2e39f84c11116404414b82a91fda40041298285050649a443b886b063214043ae91d50df14a164d38a391232133e0fb809a817f079c0328e45097200f404d8919122e28e451b89a7127e495c26784d10372410c2b585fb0c0205a47a48fa100a60ee401981ab017e088c229524d807a495c533c8630135003e3e283050f6641043b2872f0f3e282c50a8a39133227cc49a86dd001e299c084924ca4ef40fc81784bb10761c943a0873b0e7a3fb48209045049e0a5c3b290111126224482390430c4a22ec4139222907701a4275901111162244942904520863fb439a926b0c4a209c4d989b9147227b45108a31107220ec43085fb0bfe180c1c983db20423e847e5805b24ed13ae03484bb052e0aa40fd8fed2002094c1419269060a0c748208f7d0e6213ac4d889b5146e28b448b89310136000c08452898e2a4082941c0690976189c27689b1136e28dc508891712864a0a943c9b323c54a1603484bb04a61d048cd82851f960f2c1f69045247e18ac4d889b7146e284448b894303ce4a0e04d800503714a0601480fea4ab1cfc9408531204212e401e9254a503130428091cb12b949fe821888d0d72411a8e5c5fb239549f61848307208216747be527b8ece1e5293cc3ed0509462e0ff918aa4ef07fc90352758c6e3f2a8e5c5ff0c0640848e58fa0a3ab155c3b74863a3aa269a42fc22303551b5643186d510bd49ce39f84c110ee220c28090430a624084938c03d24ad49be3a0919aa4db45a47d0526b89761cd431284eca4d30c7c8c95263a0020c7c141507ba0f6498c778807d0a26)) (q (ReplayFast.packedGroup 6 0x2ca049ca3f131a10f2007d03d001e01840498089010e01f47f68fcb1de24a3c4458891208a410c0f383db0e6e18a44138861146626644a281baa51f02247f6807d033f3bc414b90108127003c030903d205e067c947807900f63f2c7f687391116224482290430c4e49ac41383db01254a960f19272a54705ac0ee929f8c02011c0c3528fa07a003c0cf902f1de2224c4459047208a0fdc31289b1146e275c947527f83e6180c32c52778256026a4f0cd5109d50f966b9809a833f40bc25d80612022067c03c807b1f963fb41e7873903d24aa20cfd0111de20f948088ef100c202140408fcb1efa04ac81786271de207ec0cf9045110e411c4f0800524721ae44a292af0cb5278631381fb0136247c4cc89e12519492e38892458ece1fd43ca51cd879606d28a3c6cd118935ce48f8999137613a625d84e889cf18ac1e9924483b7492c0da419f87a649da007d03d001e3bc40ed8121033e14e42738891016602b482181d50402080c028804b1f963e848108f4925762e968ab928689cf14e409084e701612c1e25c81f513bd139e80884e70e7e130429c85010c6e411430f812103aa07140fe8fa1015a4b040288fed204249d439b861d8972277a273c73f098214e4280861f1f9640440f48121015a2c1c028804d009640847d08f49228e4ac20cfc1db0242003c778903d205e12ec0cf84e70156006c30e926f24b23fb403a873909da26cc51c89a725762244821461d801e3bc481e81db033e048427380ab009a3e848178fcb00e6077494f44e7a05e003c778903d03b6067c1008fcb00e6075494f419fa05e0484808819f09ce3f2c05880ab0a7e01348108fa103ea2e9430e8fec89cf048403980b101562c1c29f804d20423e840f486272561067e808902f03aa139c29f9021033e07f47d08601174a3fb495b9045110e220c82386c920860f1430c86b9073e35225d2c4bb04a61d0414283cb07f2411439a862513bd067e81784e70a7e40840ea90111f9601cc3138b070eae2e9439a8731208a4104443819f0e723fb20cfd0470d721b248178fcb0c4e40441298285033e49a42599001092e35ca5d2c4bb09da26c49518a37208a275c44191cd0cb12c1e1e583cf24fd139e0ea90110242139c7e581fd015a012c7a4813d024a40047be92911fda4ad495f44e783aa048403980ad003a014402690211f424aac7f686270e820a141e592b083b7003c778903d09ce130439f85390a021aac0ed8893111622448229043104e2c1c10080af00a2013495d90211f4226b4300870b13da289441c4b07a08e3f2c31e866b0bde1b0458380af00a201348108fa10c0207746064b0784063e8430186b91b05076e29c901103b602bc028804d20423e8430081f5181a212c95241db8e7e130429c850103b618dc82290110d56187c0ea81fd038a06fc7d092c11fda49d439b8ba5160a2c1c4ef80a30522408401990010e2a044c2ac876110021692960c25322a1076e808873f098214e428086ab1f964b040578051009a40847d081db254a220c31e86010bde3032960d011098214043558e4504120134056822d1fda4a9c93a8c9c845b1304129828322a2122443b83ff0c7a11041c3838d0cd617bc0d5803301b608b24b0c96102114a9e43b8400944307f405744e7801e3bc481e902f09ce222c44890452086189441392a71f9608049378fed00ea49ac4d98a39134e288495d80af0a7e408438585ff10714aee01a805124ae4082953c735097601cc91f89b913da28c443083cb07b649fe7f682532329139e817901124fe4aec3ab853f09ce3fb40fc9021254e404430e804d01564afc80888871106411c82185ff0d92126435c865d180a27642598a3902aa269c7a4804324ad187681090111f42180496090451106410c1e2839f17f2186630c866b0c394b0639c84bb0c4a0f444ef44e7a02207e4129828507f241143128735079612ec27349df8c02011c32c89d913be28e44f689a7146213443688860a57740bc93f92a720224aec7f680af009a3e840fa92a511064afe95b9044a57b21ac37c52bba05e094c3a08285015e0fe4028804d208a40847d086250c0207d46068c0f0bde18543348638a57300d4028804d20423e84385839f0c0a1344544883ca54f40440ea81fd1f424a9c7f692b7208a221c44192b5208e1b2482183c501521ae41cf8ba2a56f1ce403a862507a24a8c93552b59f4240444438883208e1b2482183c50d720e7c69f52a783aa12ec1298741050a0f2c1fc90450e6a1894273c4e7254726e44d889ed146e28c44eb8861251a209c95a527fa02240bc25d8fcb00e607a4313927f1fda1ce41e792a6a4ff49fc8178fcb2546189c80881e90eae094c142819f17cd4ace24a8355180644fc5f9527fa05e3f2c9518627202207a429f902100e612ec9598fed0e7213b44d88a3713ae196432d85ff24fd4ad6821888d208d4ace95180a9205e3f2c313875704a60a140cf8b7ea56305ac30081b90cb22514957c99913c14a8e7e59011254607540ed8fa1255b013405752a39f9640bc9518fed255740441e7873900e612ec954c627254f13b44db8a11128606ea952cfa12022410c1e2839f17ed4a8e3a08253050a40bc0cf8fcb0c4e32f2950c8870965067e43b863e831f12fc38a84df09c2063c01982c101be04440cf529383de3e8292cc61f0c4a) (q (ReplayFast.packedGroup 6 0x2fe60078ef1205e145c39584bb05363fb47e58bf901023df40f3862709da26c451b812b122e491c002809a9803094c1f6874b05012fe67e5800f1de240bc28b829b1fda0abc808874f0a5a4114315854b19792d06129828505060f8c8bb49d593aa0a12296c2530a59274e51d89d2945712e43809248941741144429042921712ec485460f8c1e48524f9c60509a312e426849e7a336275613f8747063a168a143c08504a60fe4143479d863e1e724dec12100224004778800f0042497492f907a8b4f094c2d3496b911e411a4b1c11b0065242e31384ec8023004477846d580ce1b541298fec8f37094c1fc91508dbb199c4ea8a3513cd1b5603380651fda3f2c2d3c3eb22a114b63a59278817f0f2c14240b1a39e24b2009c7c123450046156800fa07a003c281890b017e224c448904700223f2c04380131de20acc1008fa1015e014481086190d921ae48da40139216003c281903d0e7e130405f88912086222c822882701621cdc44990470a42408438a91cb0ec21f1414990011002202c820903f0eca22ec382879b1072479c5054011817e40f444890431116411441380b10e6e242c007850300e218a41ed8861146626644a2859b1f420044778807d056500462969001017e40f4445904501620f6c39b80711122410c413862910c228cc4cc894512161cfc00785030a42079c81081b90e2a004c3b088011016410481f87050021166e0b581dd037114b60588071017e40f444590450e6e093c1ed88912086209c3148861145e28444b1827524fa242a159c203255908b62cd867c833f130404386370a0102c605f8407207a242c39f84c109ca003c2818fed04a602248cd850105060a144488fcb0d560fb4821819f1de20acc4b589a3137a14b42ff863d0cee17bc2138425015e02c402681191f4216940ee92690f663004800835f182d067e05f903d12161cfc0448253050a0fb4007850309821404355919b0c7a148433586770bde17d4810871509c2468437c876100ae169a05fd03d12161cfc260800f0a0640441168fed033e01f4280861f24ea1b5437d87150e26408482185ff0dba41144138737017d1b761168fed202240f4485800f0a061cfc260819f00fa140493a888710ee411c36486b919491b56808822d1fda242c81e873f001e140c260819f00fa140493a861f13e6411439b82910ec240043e2880b1002205481f9041208e1d9445d86d50dba1e6a507c8150ec127ce485800f0a0640f439f84c1033e01f42809011045a3fb493a887705221d848008801208227cc02680ad029e0dbc7be830d18f527ce48584c1001e140c81e88832086472c39f819f00fa140443b862f202208b47f692750f42014432084df127b1a4430b47a1a08640447d083c50c320e7c6984631801a04220cfc22d033e3fb2116d011207a242c39f84c1001e140c72282530112140430f863105060a141e58877208a1e848218827045a3e841e281f5073e24f40289253015d24f67d09043204217fc30c92b717f2289c0e289991f9624f4951422d8982022428086ab009a02bc05681fd04591e86182903d12161cfc0078503111a1c4c82387610f8a1ecc820872f11761b543d086dd945e28445074631921640f404490111de228ac48590111de22d049578d59208a41043979043104e40f4007852120421c54485808903f61cfc28184c10a02187c4308a331332251436e85ef0c6213847e5805b00ca4a5236ec90b207a1cfc007850309820224280852120421c5435586dd207a242c044929113e54abe81e800f12160224281873f098214048f0c87725812d0681e890b01124044515903d110641144469047001e14848108715121641045a08d5987964b025a0c8bb0e5e40f448580890e7e003c28184c10a02187c36a8a2f1422283c8c98761060a1f143d04a2ba4d227ce15490008dbb1694336855109be47848d040118e5e1d944308a2b146628e44cc89f3128a1b7400881b8921740f481784bb168201846ac8ef100f201ec7e58fed0e72242c808888b11224114821862707b64aba8cac8010ec1242e8178b411ab23bc403d8fed0e72093c03b8f7d00f23f2c03084bb207a0f3c8ca873b0e7a4104822830d0c56242a8cacb411ab23bc403d8fed00f23f2c1e7902f0e72093c03b8f7d00c212ec0078503207a141c31391952042400438a876110024104186890aa55f209c43092af145d35668178515001d285618387391ab228544cc8935021946565a0807b257d35663b287cd0f3d2d06817800f0a0640f496188931116411c82285150a0e1894778902100a202bc10084271f9618fc36486b91ab22d041ed91951fd94b0e81784bb001e140c81e90110a2a141c778902100a21c5496180ad029e3df403792c50ec21c943a0873b0e7a3fb48209045049e0c3431283d11217242c13a52c59002168a961d03d202240049618741257d4b0e800800f0a0e408481e85030a2a3bc48088e45031e4afe1488feca577154433e418f897e1c5402884e109be1a441298283050a02bc0568761031e4aec95f88990c2e201c33b85f30b0e037c01952bf911a210437c87a70ef6207a95dc3f90411169e3bd85868b47168c33985a6a56f1c2c302883ca56b006c0e552af942226dc27752ab82124aa651b892c941b28b4506529985a21c1c2b59298a51f00340da498d8232) (ReplayFast.packedGroup 6 0xf2c7e5901103d2130405380a90a664084545904507fe18a41c68033016a06ec4a18a111266043a545c00f0e02094c062874d002201f4141831f20821c9c18e8f7d06320c148a883cb1f9607a472283f305de1d4c4fa8a3715150bbe00787c50f8e1f3c81f904705de129c1c04a8b925a24fc947810e8db70044062807d0db640840288533015d1b6e7788253018a1d34008807d05060c747be831b060a45447e5901103d21b6c055812102aa0dac7a480b7008604145ef892f0826126451c8bdb208e269c1c3925707fe220482146db89723f2c0f48011009a26c47d086db0c024ae4545884b208526c625c8011001e00d4026804b1f423d240b58a2b246e47244d24995808e28aa368c11902c50316062929313623f2c0b68011009a01e44ca800f205e144c36880c503aa1cac25d8299015640440908155029e49647a48f7d09da473e05b91a2a25f19a4892c66d0b4126c60f180c4932b1b44007894f852a4002195c71b065524c6244912e90b7253c21e87e793de2652368cfed018a24c47d086d1136102fe00883d3208a01ec129800f017e411c44790430dfe209c3a988610fa60f2c92f90408da3004403d81d503c6473c7e540bf802201ec129800f0fce216c3a990410da21d1c05f8860946301ec12991d70e8e0ca4196925c936303140fc901092cf0b1c069493183de0312270c7d30ea50f4e03d852c850b26644b340c5818a003c00884e1040640448b5801100f6094c007902f0e5612ec28980c509c207f47e5862709da26dc508894307a61d2c14283cb03750f4e008800f205e144c06284e103fa3f2c313872b097613b44db8a111286080c808904507a606ea270c931001e40bc289872b097613845188fcb0c4e13b44d889b7146e28444eb89430cb61ae40dd9265208d28c6270800f205e144c00880c5009a1cac25d807902da496427689b1146e275c32c85fb035210848b444e189c224c24b5c61f039d24c60088fed00f6003c8178513018a013439591250a5a02ac82281210c4a49ac4dc89b513da28b44fe8a311262473c31f896b0ea649cc800814f02aa3df493bcf4924eb02dc083496b802201ec2969045001e1b4437f886120860f2c4b55273802201ec129800f06be1f4c6019041084a497e3a38284a39f0fac8b45125802201ec129800f205e144c062804d0e5612ec80891251f96189c27689b71422250c8e79001015604840a78f7d24e60c140dd83cb04fd4496808801100f60134007874f1c8a05b48e79001015e40f405585431136055425f871f0c22040427186992249497614283e308a5468e4da8a2d1262041a505c21b01a903168d18fed018a3e84817801114163f2c100925c9417003c289872b0976189c27689b1136e28dc50889d7128619642cd860307b6282a92ec00f205e144c8d18fed018a3e84008874f1c8a01e492e90451112221482390430c06497c800927500a202ac0aa86c91e921ae410d8c15176e2f5293ac5430c32303292fc295001d497600785130c4a49ac4d88a3713ae1964301904324a7223c9469046a49315442c35215829e3df28d1c0c51f42003c817872b002201ec29690450a26189493589b9136226dc4f68a37142227f451889d712861964301904312d60f2c1f5859b1f9525ae008807b0a5a4114129800f050a1d1c820896b10b71f3c45d87530da2216a4eac6ad2345031606284e79fda1386933800e818b40bc00790110a263e8439584bb0022094c03d80c51f9605ac31384e709da41144db874b24a50316008807b04a640bc90a800f2022144c7d0872b1c8a0aac81e9001208a189493589b9136227b451b89fd1462275c32c928d0bf6180c30090472086408438f84bf00a2138c27080a913aa0f2c1fa83f1037a218401986d1104a1d4c3e280c506fe0df425391e508a503162aa84bf04a609e418f8319063a1be4062857f0edd2756008800f0556400403d825313a94856808800f22d6003c80885131f421cac25d801104a601ec90a90450e9649247e5862709da26dc929ca11128602fc2cd52499f42404490a9045002201ec81e5215801e144c008862524d626cc4d88a39146e248c4eb86590bf6180c300904320421c7c25f805109c6156c008805100f602ac09091cf200205540a78f491efa00fc10d80b701a9473e155800ea39701ec057516b85323fb283dc0ab0032047a171c15505c6074281ec25307f245aa273c4bb09cd3bc6808800f1a630aac8004c17920226ca4dec08f13e91b5633b86428023003c77882af2022004403486d5205d00460078ef105363fb415790110022169c7e5852b03ce26f460b84f117c131ee355863c982f26f4778800f055e404414d8fed0022022429690450b4e3f2c0f3862917cd26f6778800f055e404414d8fed0022094c21391508f3b042405b8f4880233bc40fb800f205e1cac25d8ef10a2e1e7430f84ed136a28b449889b1146e245c4d98a39134e0a6c7f682af202200440428081137a18fc7be809b1802000c4f3c305021100460078ef105363fb412982af20220044800852d0c7e0fac4f34bf987d602148b449bd801e3bc414d8fed002e02044de929c8f3b003c778902f0a2e0a6c7f68253055e4044008900117f20fac042918b04fe3e8418e879d00723df44d88a37122e305c0ea9276982f003c778829b1fda0abc80883eb0399)))) (q (q (ReplayFast.packedGroup 6 0x86c61840b5a5522692004c0b500120754278929300220004171c079241507b60aa80aa816b0024008800100f202d480882b3252502d600481d50022000403c81ed015d00260088001001e0c6c3a685a720220c0c0008009002201e4260831b0e9a140431a85a72022094c722800f055602d48a890010b4a0fc40e283f50cda15441cf80af05c640840268f490452147c7d0821b179d0e7e00480010e9a067c00880790982140431a85a7001e1d3c72283d911350c6e004831b20220044000820100f2391400780af056601440258fa120423d24300851f043630345db8bce863745ac00742ef9096226a143c079039f080405740bf84024692004c011000201e400481fd09e2482a05ac2530022000403c800f0556498a004c011016a3fb43a68253017e003c29990210e02140c00080791c8a3e843008995135a269c4d589ed147228444fe89d91276196430f81cf1efa0a1c3a982ef0012454414185a7253e0fc4808839f0556410c800831f22ee41043e788a7208d0a1e8108fa10c020004008800f0e521c9c822904107a60a1c1fc87c10f4220ac43f42ef801e26544d28a37125a26b44f689fd0e9a094c3808011000201e4722875322a20a0c2d383f1060a40441559001063e45dc82082ef024205543ce41cf8e9a0044007859d05fa4104800872709c102d600880b5000201e4278920b09e2140c0088533204202d4007872d049e02fc00080791f4226544d6829513da40044b281cf04ea01b47be92b50175073e281800f002214cc81087010e5a3e844ca89ad13da27f43a987c50c02269c51c89d90cba26a45168925052a400414c9011008e13c405a800100f20c1418d8f7d0c12006c05284e7039d1826008800100f202ac09081551e921ae405b821b208e034c25482c706f50c6e281800f002214cc81087010e5a3e844ca89ad13da27f43a987c5052a400414c90110636053c273c42506fd02fe05f8d591fd90c6e05a800f0022000403c8601132a269c14a8a392002276405d8659003625aa05fc4f1079600040e680b5801e0004008820124cd00067e58001202207840009011002202d47e5800f017e01cc035902f1efa1d34181cd3105fb01ec129831d0505087617e8443060506ee33685a4817f031405a874d002201ec000831b0a061304280861f1f96003c28f902100a202fc10e8f7d0376250c508893300f6094c14180ad060a048408643d980a2130438f864109be183430492ba843b0044000831b001e147c8108051018a02d43a6850300f6094c10e8282817f03146ac80b481731ecc40e400b82ee0822000cfcb03c6003c7e580b900d63df405a801104a601ec039902f0e9a0a0c18e9001065e41043e983d3208a18a4394800b131a140c29990210e0200043a985ff13f6410c50889dd24a5002e05a801104a63f2c05c8073205e45441e5807b0e9a0a0c0358f7d00160f4c822862904063e845d280bf043b046405640bf801e1ca400885030a66277c81040b99f96078c7e58011016a0f4c822862904a603148a883cb00f61d3414183050172003c77885030a6640849588fa1009a02ac3948701043a3df41ec90010376250c4a28a11133227ec51980be87b3048400881551e9202dc0dd810512862844499421d818a130400880b500f6094c7e5800f063a0cbc0889001208200cc3e981690ea626f40dc40b9816a004412980c522a20f2c03d874d050613041e990451f9618a4722800f04063e8454590210a66493c28040b59f96078c7f6800f129e18847e58fed09ce08747be801101723e8402680b500e2031403e83d90156411409081550c523d2405b81bb1286284449981068c433f2c7f6800f07b641144a783d980223f2c7f684e701723e8402680b500e2031436d85332042140c03e80ab02aa22144448f492086411c02185ff0d720f5692b91430cb9087600880b91f42013405a800f00e2031403e894f0177053c05540b980e2031400886db0a66408425c8503001e093c7238e4302d618044ca8047134a269c4d58a371472284447e893f13b224ec00a92a3030608747be80bb017206d422e83d507b210f44cb89a313d6196432e86230c421a04333421f829e047a10ec071018a004400780b500fa253c008814f174a02aa05ac00f00e2031400886db0a66408425c8503049e391c7218203014e02a47d0816b0c02265402389ad134a26ac4f68a37142227f447e893f127600549438183016a3d2410c821f043a03dc3f38f7d0f8e40fc178894e8f8f01c4062800f0e5a003c008853320421c04281859d20821f1c3a947e780e248e405d80b9036a188c31083d507b2199c21e87e713d11b6e007894f002226c41018fa1174a01c4062807d0db648540564ba58022014402591d720422e947a446db82d601c406286db002201f491c8941128628e450889a7126647248ebc011001e00d402890211457147c51551c9815a04840aa92769363004403880c500fa003c127894f0022003c05780b300a2053c8108f7d0a3e26c2778c0c50db6004403e800f056602bc7d0805120422a2e25c87010a3e0fa236dc4c10db6004218dc00f20220c6c8b546db8c3e18a4201904486370044062807d0982094c3a68ef122a20a0c18f831d0636140435585a50cee21dc31e431b8db63bc412980c50e9a004403e8283063a3df418d830522a2) (ReplayFast.packedGroup 6 0x354c03e8d3113dd354e6a9805102c602b26a9c9ef132234c638a8d2392a6168a606c50d201d2ede2868fc893df00044f7807d132d27be00089ef132d2ece71f867c976348c400a49ef80a200240008501080626544f586df24da137c2a885a50d4e2ebc4f7842716522ec41ed8525209d2ec6651864b19492ebe104861111352ca62928fcc9477159c8e24a15a28e4712004cb29175e01e450a8991001201340258051147600025d7c079142a26440048051135a00025d2cfeb201e0a447ff4a15942a2ca603c92b50011277e4ef900e951702d40834a3fa0623fac14a8ffe942b2854000800900a2012c0e7804d1477028c4e08bb1225e278c4c28615176619145d74a158012006c03c81cb00f227ac000800900a2012c0e780a3137e270450a4a399e7e159c7f44a37a01a159c7a141cf8a4a14648114009801201e400081cf132202bc0ea820103fa26148078f9b0d6e14346c38625203613847f386db136e45cc441865d0c06406251aca1d0db527ae3a28500839f002403c8001039e265c4f580ad015e04841008f772026403c7fd8a3380de28be35b8a2d8e561fa44628a1da3a6171a50ac6b7176527ae0e789850002265c897800900f202b40578155040207f47a18f9b0452086c35b8c54839f002403c80010a0226543a289bf039e27aa508c5251efd27be2928fee93db1fa43ec904a93d7405c7bb90131fce1f4418681330d6e14945d98d231b120a541b78ffa93d3159c8db49e58e36137a4f1c6710cee16824efcfff055640c24eec0db006527163478228938304cc09f8f38801301e400080ad015e04840ea81fd0012058c4e0825309c226542d189850e8e0a0c50f87b3037a27144d686b71b0e2ca46c4803301ba33ec1aa8fff1397189480449c5a25e12fc01980df0ab2137c26e85a10e3e19c430b49c1800227042d189851386101c35b8d87137a1cec4e28fe51fd612543128d6525423fda4e2c2911f323ffc36d89b5136e240c8b985c70f8a1d8438a8ffd0c0219724e1c50d1ffe0a447f549c1932226f64de829905563f924dfc87d0d4e06ea4ded00305223fba004c079001226544dcc5a313630c7c4c7c7470505002603c80ad02aa02bc0fe8407000200242d18985225e08a44c789530e2a1c44389858b078a18644d686b718aa35f469f8d8303023cec2b38f9c935b1464286901e931f1adc4cb8c5512c20a647d1821b1e9525867cb821b1e7d0026090840709ca1304280819f13221c9437686df0e8a258400481d50242000435b8525131e1f142e389c9139a0a648a991731f2e251432e8fe90bf649b24c7c0010a4a1adc4d6898e801300cc2ac91790012074a4c7c1bd131d26b600082991fe61f448ff8d88931f000429282991fe61f446b3840f1aa525867bf8fef1e96263c825806d016e0c344b08274934f19a445749a3879607324ccd1550029265e292850d206126563a68500932704cc0a48f7493231cfc280498f9fde40c41e8819f209d261643e86a722490fa60ee83e887b314cc1ec498180da28524b5c073248d25a6290918492cb07bc943486580e621924aac5152485003e25f800e83db012c0f640bb80ee02ea4a9c73b2329253e3e692988cbf12ec91f4323900a0c8a2b8c65f0ae1098612682608443084411044cb8972132a266c4b90999134e25c84d284eb093c13a44ed897613b245ec8a11179230e45088c2917f228445f44ef897613ba460c8a11181251628f8994928727bc4e247c193321f0249ac999126924ae4cc892a923f266448f493f93da26e2494c9ed125124ee50e89c2925b28d44c04925946a25a243fca3b10fd20ae51d882a924728ec4e04667947e199a486ca3f1309241e5088a2e920b28444aa4903945a272a47eca2d12a5229e51c89228a9f28dc2a747c7946e1f1a333c9e30ccd21fe4f286668a9f26fc2a7443d932210f2422c993087920ae4c7843c802b241c00a47e7920a00523e3c8fd00291f0648680148f43084c5db44eb80de13aa201c4c108050fde28a83f68f3b094490b46db80ea478a31ac4bf12051886242913e8c1b12fc8d04609810a466a2fcc741233d05d610a8174858b0954162428384a60a0a140c2530501089e10982268453084c114422f842608ba137c25104dd09b6128826c84d30944134426b84a209aa13fc25304fd137625f84dc89c712fc2714501898214021c8c2570721139e26285f884cf094413344df897e137a26dc4bf09b51386042903c80271abc009419f8e92067a1fcc08524dd0fc604092908637122c422417381124582062c4bf2305030e34b9134802301bc03a8f72801f15e426f4009889a11241fe4001801e00440008079001240bc062806f00ea3df47f680c30636053c80082ab20220fac8b48fa103de002481780c500de3df4008831b02963d24061800100ea3fb4007814f20020aac80883eb00f245a47d0821b039205cc1f8903d1c8a18e4334822917910c6e0048011000201e4061800f0e9e469418d80aa87e3030c004902f018a01d47f6806f1efa0044000800f07e2053c0e6900107d60aac80843f18022000403c80c306050e7e01986eb05050c6e028854286074ad405540c3801240bc06280751fda094c0378f7d0022000403c8e45001e07f41008fa120220aac81e9001208a0bf40a7831d0c4a1d1c13f81c5018648143348f490452)) (q (ReplayFast.packedGroup 6 0x1adc333c107126a1702311c06d1f2a3cf46e58dc70bfb078c2ae92a9011e041c086800d04e606d22aec6b703c625444e389d70492091c2e0865d0cb6116434382210aba17f43118666a08326a4481902f8d6e17026b2c07d03da01b4127902f1f9a3e8c6b28f4aa05f1cb43808abf22a627dc3a9902f025216f479e8f3b03ba390a55fc945157d40be7f98f951e7528de03e920b146d3f461dc8612946f01f40f6806d049e28dc0f68fd0946f28dc7a54fd19fa23cec7f9c6b703de390a7e8c4b9016e06c40218c0b1349303e0048001152702a40998a7b80021adc9078b80915701b4004853300fa140c0009023115607b47a28129016e29ec7e381e30d6e041c49992a922e6271c32d85c70c521f948158889205929ee03e920b00fa07b47a28f9d007e02dc094806d049e1adc0f7821b125615a481289d11816271c4eb85c70cba1f94301902d114a40a24e8ca7b138a2a4a495c5c101aa24ac4e848ab801214cc00080a9040204cc00086b71f8e2dfc5c086290d92222481545e380da093c004853300fa140c0008ff30bc622ac80981ed1e96159c51b8fcd03d21adc5f4917117c528de2b38043016e04a425c8a37181617ec30089211f4603540268219020128de25c80b70ace302c60748ab853228dc055804d115528de09081550d6e28da455c18f1fa1178e00485331fe6000428180a9115640bc72590131f9a0f3c09986b717022dd42f191ff06fe0e045bb893108262dca6b2c047016e159c6b2502f8002002428185331fe602a414c81330d6e28dc5c085e323fe2e0c1c087dd05e2405251bcf43146e3d22333c667128d22ae0ea81fd1fa23e8c09986b7008e180432e89d913b6454c481925709a213342e3904d0e0e159c3e290491e960bc41be8381114a22ac810c485095d3f4614c8f9b0d6e390e94d89449acb12e40b586010f8e303e4d284cc98171f1c0b481ca957f06c479d4a3b8c061972508c6b70b8d27a68e086da850b24cc8b9865c839f49840d8418f83de07e47cd40b5821202d42664009801201ec0c780b3015e012c4ca8d648363010c4f4400980120a140d889ef039e063c7b88a1103c63dec607862b11163e12508cf7b1ee23ddc0f09240850b28ec000818f0012073c0d8828514222afa5dbc70b09a12afe05981212086410251dc1b113de00240c781cf157d0a160e7818f00120a145088fc0850b00240c781cf036227bc55f806f000202cc0aa81210e721b6c4d989b51376454c91a828514762f842d1873b12a620043708ac3079609d418287c30d5e21c424588cb11261002561ccbd0366327251dcf3d016e04241868fd112a61bec38a8fc7008628ea55fca111f9106c60d88f731efe2afc14a8f74957f06c47b98f7f00123dc40e7818f00022afc7bd81e324812afe03e82991eee07b415980af1e723dbc0288f7903ae086c2b38bcf2042302a0d8c009039e06c4817818f142106c60c781cf036228460f18be08363063c0598155024206c40e780091f923f0479e806f239e1b6a4f5c889207d06c60e7818f0012000403e80b3015e048401a8051009601340d849ad8c52413a0d8c9ad00d62f8465e8ac303622afc05b81d71e7526b67e68fc71e7a390c05b85671359265e028871509bd171639687392061073e0c78001039e171450841cf839e01448e545c5831e00040049047132e02cc09081cf00a21c5426f855b176e412c4f581630656143403580011fd61adc81983070fc604342e28935926a2742825c0011a46265a823c1cf00a201f40575045808e495a821cfc11f861adc36d89b51206171c3f588931fad41067e28fc105223f0a81fc6251fa940f62768fa1936e36268b9865a831f36240c78fa1000136260c78d88a05f3f347e082951f85303602580ac831f00040c781ce942328442868f7a942301f44c88a1096530a647bb49eb8a1a3ffa4e1c07b0159063e4f58b290406063a420c2530065063e420804b0002265c38a84df181a168c90e873b12a619d40c789c2965327ac420804b0012000410489970e2a49b426f869113c6224430b49eb9082012c004800100fa100c4c889eb0a021b7c26f85750b4a1a9c59449bd937a404c7f382951ff52ca65948525209e1adc3148cd0a0431a6411449ad935a27a2808d1a31189400636691c4957f041c55f92350fcd3fce811829920193f2e3008d7a9c8f01ec4d848419082391c7e54fed8c4e18a481c4fcb8002073c7d0c9851ab13e5635b8f7d8ace3d2602189e90b823bc648189a89c8f000442081cf1b1301f44f58001137e356635b8cbe935b457406a41cf935a01f44c881ce975f1adc32d418f80f6063a420cbaf0e2a210400089c113de168c4a9816316f12ebe5d78d59040626146c44e459e8e086c7cf4d8990820024000912f0452362435b8d8718aa189c721cf3d04363e526c4cf470d6e3e7c10d8c549ab300044e08baf1082356403d8b791acb26e40b14d59975e26145d78841001200046c48d651f8a35648074d899f8235647f54d6585323f348188d598d6e189c6c34d538e3649224f8c61113e12ebe004807d080627ac28086df00a2137c2a885a50ce2014493684df0d222ebc1598d319096185a4f7c07d132121066a9807b00fa009402889ef0e2a49b426f8691097e000469885a30e761d843fa85870cee1dac37c88410c2e080c4e18c0c9a63) (q (ReplayFast.packedGroup 6 0x9d47e481e317d2224c36442758012004460782850a723ffc18380010d6e01e429c853f203e140c13a81ef0ab909d613a855da4163e7a13ac06d04e90a1660780110012140c51f807d0a66257c036800102660a140bb804d0156058c06385fd060e0a547248e4d1f9a408c4d1855c8bfb01b471b8e331f8617f47fe49a3a5520432142c6b700da04cc7ce8307052a3f348118fa303c60434300828492bf000400880090a06303c03c853324161adc0368f9d060e0a548118fa303de09d630080470cba27644eb915312be134436689a304e93e767fe90031fe63e627cac00102661adc79d4a7b801202a453d4f49860e04327a3d12f13c618527a2c98517853cf60b592389e7726145c04ef1a36e258677885c285c726fc5c041d18c4e05ac4b5401180120b8c29c81d11ee63dec008873912c128de30081dd0cb1258600485391ef6140c00089611ee2189c4558a3709d9258600080090d6e14fc7bc85391ef6140c03c896103da3ce402185671e7607bc7224f3b80f239043008e45a4163dba720c65d228613325d7c6db23a617024b0c1d503fa199c7b741d180120b8c29c81d11fd601bc000850312c23f0431384e9147328dc45549618012074417185391fd614fc7f4800102661adc5d7850300f207b479f8a39016e010c905896112552ebe037850303aa02a43338f9703fa3f04545c62716fd199e02386010cba27644eb91532382451c26841d185c6074433343038c0213320e8c001001201b428186db136a48d448189b722e62a2c5d7813303a2027c0aa83031e7a189c455c6b703c6196a181c6db136e45cc4da89030d6e17042b3830303de482c79d4303a41639020e8c001001201b428186db136a48d448189b722e62a2c5d78c0b0b82156c2b28303001214fc29c88ab03a20bc471e8fce9157140c0008f3d03c622aa5d7c503175d282e0238133016e159c5054baf8db626dc8b981d51c8a07f47a28627175d3d1635b865d0cb617fc81f88831fa522ae28180011e7a189c32d912f0ebe46c44554f3d9e7a1adc2b385c09c8b1adc32e865b0bfe18043128fa711063ea2720c6b70b8219742b386011e752a2e29f850302661adc5458e4102aa49d47a24e4186063f1c71ec1e30c4e2d62181c07906052a2e0ea865d0cb6189c3128fc7205607f47ce8603110640a2333c00905c614fc29c85030002407c33381210152027c0aa86b71e8e02dc2b38a8b2416371a333c00905c614e429f901f0a06000433386b7026638f472281ec9c7b031c7208e3d00da07547a48177040607f48078fc9079e076e099855d2552023c0ed4f499f3e011c300865d13b2454c92b84d1099a40dc383855b2066202c178838101fa119445491168ccf002417185390a7e407c28180010d6e199a722c0791f922ca60f18b508ccf3d1c2b3806d0ccd2a2e7a380431f3e391430080d522ba1332333cf47016e04a433346fda552041a2f1c4a90701171605b8a8b03610b8e2f180090a860b8c7b98f7f1ef6171400880090a06000435b86fd1ee2078c313903c946f45cc4db46fd80a201e437e81210156080459446fd80f2000402880090a061bf24e8d26b0c4a3e8237ec6b7118a26d44db91c1120645cc4fa85c10dfa156c7c0871b09c617ec32e865703f207bc3128f771ede27447c242e38012178c2a1850300020b8c7f78feb00de1cac46289b5136e4704481917313ea1bf47f8871b00a204cc35b85c10ab6138c2fd865d0cae07e40f181ef0c4a3f9c7e08f971fee01e44e8c3ef23150b8e00485e30a86140c000824f00da0b8c4e890310db626d44db89bb120645cc25d86b7146e3e547a48fcc9f2b01e40f68f4b016e072c90581691f4600fc3e049eb8d1a22ba4e8c001026600040048503181e27440288c0b1b8e1b6c4da89b7120645cc2e385c10fca1f742ad89eb1e93078c313865a93d73f5c7e7871b09c617ec4f586569b8f3f240f1898517d1302e35b800093a3014403c81ed1382274436d89b5136e240c8b986b70b8e17043f287dd0ab6482c605865d0cae07bc3128fab11123ea2605c5fb09c61c6c38f8fa50c06414a4e8c9c124163d1c05b86b700da093c7228f9f03de00fc4e8892b1816156c2b489d72066197438d8d658bf6138a549c6ff0ea50b8e2f180090a86140c00082e3202640c436d89b5136e240c8b98a9300a204cc35b81f90b82196c32e855b0c4e17ec7e684e300f21c6c0f690490ad23d2a549c6db136e45cc4da8903146f075402881330d6e170432d865d0ab6189c2fd8fcd09c607f438f8fa30c064132171c0090bc6150c51b82e28dfb1bf43ee875291572f142d98bba85c7000400485030d6e04cc02888ab0532403c36d89b5136e240c8b985c70b821f742ad90150e36138c2fd865d03c60b8c7e248ab800200242818133031e22aa51bc5e300120754281800102661adc455829903fa403c7e286db0c4e3e82455c0010d6e000414c900f1f361b6c4da89b7120645cc2e3865d0cb61f943018625203a4064440901a8bc70024281800100fa14cc2f18f731fde2a4c0f68f3f02521adc4554935a3fe2dda455cfe91e7e28e47a445e3801214cc03e85030002178c7bf8f7905323ddc31181ed1e7206c42b389a912062704817462384063fcc7b745e38bc601b4004807d0a0600044558c0f03da28dc6b281771382188c7a580b70ace) (ReplayFast.packedGroup 6 0x3dbc02683b30156058c0f18223037205a40d141e98216063c7bd861d1ee2189c004801114f63ddc0f485a31eee01ec3a38e4705063dd419682ab1efe1d7c9598c1a90c3209c92b8861120e26aa30eca7b0216063c7bd8011001200042708f850e6a01ec281862513723dfc3a0853f07f2287c7bc8f77079607e430e8e44937313847c286250d6e1cd403d89b90e8e391c50f8f7507d60aac7bb49b99f061f4450e91c2935b108c255418f9396004403d874d021600242998f790a723dfc28180010d6e063c7b881e305060c144dc8e470f663dd43f489ad1835063e03d85a724163dbc0c78e429397004403d874d00120a0c18280a9021614cc7bc85391efe140c00086b713463dc44dc8e470f663dd43f48bc5135b18a415589ad1f0926e600086b7145e3e0a4d6c52d1eed268e0ea81fd1c863dba05ac0b70086159c05a49858086159c3f2493592e621123f2c5c31392271c8a991c114291f7603784eb06163542367c74b0505184616186f885c719c433b85a4850b19d433d85a083b701ec4dc410d8c22138a085c01102161394004810d098e150c14281db07f20f4c03d80010e820a0c182806f0a061adc1718fd5207e49ac4db91730cae17fc4488fd2850b04cc00041db802201ec004810b09ca000408684c70a861d041418305143e094c28186b705c6076c2708fc503f21b3c05485a3130a1ee454a82848d9f168c4c287b914e60a163ae92bc83b7076c1428fd485c7189c17185c4850b01bc39a89d1254a07e47e241db80de076c80d81f90cce3ea40fe920a83b701bc93589d1136a07540fc81ef246a268a086c0010266000400481db0d6e0044085806f00f6140c08683d3050a1d0429f83f9050640ac7e383050e6a4a92142d04f13a2078c0f78fcd1f460fac8c5410d80120044085800103b601bc03d85030d6e0a143a0853f0506403418281f913a240ac2708fc7021a189c171c93322e622aa142c0010d6e01bc272901303f2274482784e11f9a189c4c28cd083b7042c037800100220024281872b118a26d44db890322e6076c09980010012140c508801107a6002403d850300021fa414287471362287c4e583eb11563f0a142c4e50b45076e099872b00de23144da890303b61f4450841db80de23144db9173136a48d403d81db05060c1408641db8e8e1d2c80b905903f21adc312865a826b1c9c4e6410b8216004400081db0d6e04d481882e30d9e0a1480746cf87f20f4c3f2428585c6076c08580010d6e04d481881f9050a3f245f38be91fda221c36442858216076c00080090d6e04d41718011206201ec29f828485c7076c085800100121adc09a80a91f2904d600880090a7204d436782e320251b3e2d383d31f9a26b43ee42e383f212545f491ff17bd04d600892c1001214e40548001026a0b8c213849520250b8e49a8b8083b70b8c00480110002042c09a874f0fd2076c19e807b0a06277c1e990390e521b3a3f2cfc903c63fb45f346cf80021adc2e38dc7138e240c1f58a0913f2287c13f87530e8e0c14367879f20690b8e000810b026a1d3c0ed833d001202a400086b700223d144ef83d304023fb47e441db8002042c3f48135002201ec00485030a661d3417192c105060f2c18286b70b8e27244e3890322a64aa44fc82ab0fca1c040d889450ea61ca44d185a707a63f5472a8e5900d6078c0ed49a39f3617149058fc48fcb40342e285a71f8d1716035810c85c7004403d874d0012042c054828300021fa409a86b705c61ecc5c1410b800204cc08543f384460fca085c0010012004403d8503021638dc7198fff0a7214cc96090031ffa0f2c7ce8ff30b8a013490580ab1f86058c03581e3018e076a2e2c1d51ffa400c35b8e331c6e3e7472181fd1f8601ac2e281da82170004004801100f61f940f689a30d6e042c818853f050a371a085c07b0a0614e4299874d1e96408c14180b70ace0c142e089c72552042a4d1c01100f607b44d885a300020024008807b13621adc28185330e9a0a0c18289a3145f1c9c3e885c7139b271c4818a0913f21e7c36787529347409c7be8f4e92c306c42b3896092bf25148a087528fcb000435b800901520044124c07b13620b8a008c0010022264c00080090a0609247b980111eea1f947bd895f0d6e28d24afc7e90fd63dfc7c3889305223dda3f2cf750a720a547bf45fd909e184a2aecbaf0cae156c6b24249849201bc0008c0f0022002428181330aba3f942fe8fef0a7e3fa435b87e50b8e271c8e084e924d63fdc3138fc100f201bc0e6920b07de3e5c0c786668fcb000435b84e50fd63fe444988871fce3fdc0fc8625130a30622fec06f0a0628ba2aec001002204cc124806f181e002428186db136a48d42ae853f1e923ff435b85fd1f86189c3eec1e317cd17f6037807924163e640f786668abb0024281824900021b6c4da9235026601bc7a4801120060024281824900021b6c4db9173136a240c09984e50d6e0a642a18baf0b8e3fec028855b0fba1f94802900b0e36138c2fd86571112272a13ac707016e010c16880d722ba4712124cc0f002200242818001026609d47f28feb0d6e14e403e85331fde3fa43f485c71392271c4e69153255224144a28f9724163f0403581e3021a0d1c1244285a416407c00086b71f3e26147a391b484eb00240088c0f050a14e45d280010d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x41c7df83032212188c03c85bf21d2011c30080bf0a8214e488190f30db626cc8a984d1099a1bec387856720aa3dac02782e904d502fe3118079015a02fc02788ab21a5188e181910909de041c7df8fe3137243cc03e85390b7e02b48748035009e012c82a8f6b0e1e188c3e049b9820e3efc0ee816b09de1ce4313896a860713bc0838fbf0e5a0a6414790d320aa12d4027910d0c060c0c879898f1fc607744d1c3b30c4e264e48489b6921705ac05b803f1215263e03c820101550c0e03e80ad0a6614dc181490b8976305c1d94907809e099a455c28b20a91f0614590d289df171c881815b0a0613bc88485130a3e43cc874807d00a202b23cdc58f221513be2e3910302b6140c0e78f9300da093c0838fbf102e13bc87485070c0243cc03e873f015a1d84027804b0e2641547b5910d0c320e8405b865b1fc602fc1e281251741196e02384b902d6266495144ef8b8e440c40b815b0a06073c7c9806d049e041c7df80510e2a16fc007876100fa01e47b5872521e63f8c05b803f097605ac31387c1137613ba2e3c503039e16ac292850d0a32442487990e900fa264438a899712a61576355925484930f3c5ba4107809a041c7f1807903fa02ac0e78f93009a041c7f181fd049243cc03780790242056c0aa91031ed61adc28680b7247a15748428e47221613ac4da9235120604242e383050fa2464c884455d8a1a07f403c804d0db62ebc4db856722e643a429f91092416187c14790550e4615721f4c6ab0c71092603c80ab0242056c0aa91031ed61adc057810fa206140c299853921d23df48844107835e0134124910302b60fa4879863f0c4e041c8848541138602cc842820321a610041e78ca2820f0fa48798627035e18fc124910302b6073c7c981e300d60134289872b076625ac4da89b7127e05a4006923522e627f465e853d21d21c043cd865b021e2b345f38acf19a20c14050837d0066041c0928f6b04720384618465b8d62196a3cdc7c50ea50fa6124910302b6013403e85370159092602681cf1f26092488483e9065e43cc2cdc07d0b1714e405643e98d6e073c7c981330b5606bc0aa8f6b016e0fa4879807d0a722644355863d0cd619dc1e48587197e265c28c90e887d301ac2868627234613a2124c6b7039e3e4c09981e300d6149412481551ed602dc1f490f30e5640421f4c5ab039e01f41f490851c8e1d3488582830fa20dbc2c584f11981162e03e8995015226fc60e43e980fa0fa4299830287d30acc14c90d28493149435b81cf1f2604cc2d5804d065e43cc03e81cf015a14cc181824921090cbe35b81330b56139479d41cf80ee053c0e790e900a216fc05680ab2212140c29e85330b16440c879832f1f7e07f47f1862714720eca197c077029e073c87485bf22120cbc7b58051015a14cc879853d22060fa47f1863f0c4e05dc09f86b704362f0c4e28b6887d305dc03b814f039e43a42df9109065e3dac02880ad0a7a440c055820121a61e6c09f86b704364154391826b05ce089c8f88b6a839f053c03b88ab0a06073c86983e9210a242c055820304023efc7f1859b1366241c4d5915512ca3dac19791090a7243cc39c83b2920f073c8698077029e242c05582031f7e180402388ab0a06251426891090e1e241c82a459b839e434c03b814f121602ac1008fe304063efc455850322a624e42cd89651ed5242e1f490851156140c01a804f009a41547df870f051e442429c90f307eb180451484d087d3073c86988ab0a06053c03b83f105fa0c74884874d04fe1c0487983cb07d63f8c83d80730972080c7df862707d1073e4558503029e01dc769879b20aa013c4839109065e162c14c8f6b210a0bf418e86df0e9a09fc135826d21e60e1c17382e108a60fd42418fe306fe01cc2ea88c5039e440a483c077029e013c05588ab0a06131c29c85410e2e43cc881826b04da0ba41c98f6b031e159c4838fbf03fa3f8c31f813f0c4e2eea483c04303aa180409a861d8c3a26aa455c14f00ee02b401a804f009a012c82a8fbf1ed61c3c18c862321a61e6e152828b22120fc48424623817e3f8c300896522ae134218cc5190a0e0c64881461da2aa086c0c445bf80a214fc056459b808e180426684d10ab61c3c91d82e920a9162e392872d05fa4212197c0bd0096053c03b832f01564154174921f01f603dc2c2c19508d60fce34c9116865f01dc0a7828f210a0c7490243198b2243ca181d10321d20a54147829921624154869804f1fe63efc10183b503da02ac05d82671ed604847c982c7008602dc2b381b122ba035a0c7c5850cda162a09ac0470605042e3a6811905050046197898e801300040048503002201ec0858de9031e04842cd8f7b0a7214cc3a68f7f1ef21c0430e8f710f364b0414183051382264c35b89b106323e0c31187270fa208243a981350b7e27ec2ad856522e63e0445582f10c5203f41f98f848f3701ec09080ab0096270230ec5331ef214e47bf85030c3a1adc4d1461d8a723dfc2d38f770a663de4380807b0242140c055879b006a012c0268f851e722afc7b787290ace454c30081f513ee39042de87528b37063c008800109ca168c7238992876701cc48541e9907e1be20c7c10b00220024281818f1ef629ec30e8f7100e6189c0f483d31f0a197c4db92310b4637a403d87471c8e28c450f83cb0b36) (ReplayFast.packedGroup 6 0x188e03690b10a0614cc29f90f3145a44222e3c1af21e618fc313850d19f1091e3489248848b3e4c12c800b024201b485881571ed6087416581e3020a3efc5eb8203053a434a082c0b705960104035821b01a6248449392a9120a04141a38244820f0934005806d216243a40838fe305420a2414e9109210a434c03d824702a2055c2a08f931ed60acc448806b016e3efc88683a10cb5091e0838fe321d2078c03690b10512421403d82a122121d0450f83cb05060c1414e90d300921c3c12c800b220614641238f9302963dac10e818f0b8e0b2c2b380a919ed091e35b851903c6002c09085f312a2269412383cd09a2495c10c8fbf0bf6443410192968be701ac954808f251e04122e3c5ab21d209648588f6b043a063c165856717e1041e036832f2161002e083800a89df086c5af43cd8c021342083c07900da42c4769832f20aa013c4c790d305560a44083432f85420a2414e9109210a0fe486943278542442205ec2ab21a501c63f487d30f36440a005c00b1ed6012c05e90f300fa01c42c5910880e302f4879800b1ed601c43968727210a442c03e804b00da42c476982ab054202ac96090d320aa28c420f810f85e6099a038c0bd21e601c47c9806d21620c9c28185330a6e43a488187010fd21d4c03690b10fd227e4481810e864f02f4879807d001630347b540bd9fc601c47c9800b1ed6012c05e832713864212193c62700d6012c03690b10e720a548848327136e48c414890d3016607541018f3d1f7d0c9e31384ed002a141c164d10321d21c5400740bd80da42c405e910905920c6614a90848593140c7f186271f2601ac05e91090e5613b44d9915300f60c64881853d21d225147df82c901550c661978f92817b3e4c2a0832f220501c60058f6b00963f8c03690b100ee02b40558503017a4214038814921e6189c39c84ed136624fc8a989fd0522434c1018fbf051202fc82a9109096a14fc886904521d1052603690b10a720a5488440bd80ee002c7b5804b015602b405e806d2162094c008910b063243cc26085330a7214dc3a692c1006643a48849103103a0a0c244838d0fa60ffc1018fbf02ea052430085f317810c6603b80112216002c7b5804b015a140c05e8fe300da3b4c03986270e6213b44d9893f22a627f405f91090a7e092c3a090e920aa0a0c3878049238a0c9c2ad80fb23da11bc17d42cf8b2a440a00ac6270a1a13b2005c00b1f26005403b80c700da42c40568051009e43a482a821d05960c6409e8b8a802b002c7c98077018e01b48588015059e43cc29985390a6e43a48849103031e1fa42b38bbf103a0a540089084859f3f8c0058f93002a140c27280730c4e18fc16791090e5602fc92d84ec859f031c29f854121d2440c0c78567177502fe03b806d21620aac14a82a121a6421482a8011096a442c88687d315250056036813d2161002e0058fe3017e029c05082c91f7e05ac01f8014859301b48588ed30406434c14e82ab05224154083d1090496421200ac0a103aa01b48588127016e01ac06381071f7e086c5288a5516ba00544e287a124622e045be86452471092e3a08717039f287c141826d126209aa083c1d500d601b4858820321a6294452a82ab05222404884908512821d048e68a1e817f002c03690b1024e3f8c05f90f30c7e38f205fc0c70a6614dc8749103031e159c5bd400b816601b48588127018e002c7df804d0406434c24a8b770966234405f84630956112417f40bf80da42c40938fe3092a2ddc05f90551da23b545b782cf0592041c89e8266820f11d42428483090e2dc45ba8b8506160f348fc88bc817f049c0638259059608745b7400b83aa01b48588127016e3f8c03580c702d600fc005821b017e415410e824d0596296406980d5a2b61f9a05fcfe302d6013c25a80ad221a01f430190f30c7e060c25d862714da2662036c1cf1f26041c7df806d210a01ec05f850301aa056c12580ad016643a4027804b20aa3dac12680b70a0e43cc9608995038a109c7f190d300d60e6c32d40d5a206171c05fc06d210a391c885807b039e3e4c05f90f300de13ac4da9235120603547b580b709de440c0948109060a464c88487d1021d13be036908500f6056c12590e9020e3efc06a8f6b007e073c7c98e47221602fc87984eb1366454c3008a2b09a2442437d874109bb1504181c8170ec1092e028853d015903560e78f9300da4214723910b017e43cc27589b322a601ec0838fbf0096055405680d50a8214f4884894521d1076e391826a821f04cc50840d5817e073c03681db210902fe03690851c8e442c03d81071f7e02fc7b5804b02aa02b429985390a6e43a488491030e4e1f44380895e817f01b484292c1079601ec0838fbf039e3e4c05b803f017e056c29b8995015a02cc30f8051009e07540e290e920aa3f8c25c824d00d605ac5d881b8817f440c35b81071f7e086c0e78f93220604a40369085007e02dc063807b1256156c2b390e900a214cc26e89950f4248b462a406d820e3efc0e78f9309de02fc090815b02aa440c7b581ef04361adc01f806d21e6043c06a8927120a091a06ac1071f7e02fc0aa8f6b007e073c7c980b70436056c881812114160354874855b018a265c82a828f221101b605b806d0db626cc4da8a35114e48d447e87c501a6042412582c7060a12441bd40bf89de)) (q (ReplayFast.packedGroup 6 0x26c8698717123a09b48b983b5076e3efc886889322221ad451d43f58106002c798829b055a4214858831d07b31d34141437980163cc4769810f2206091c7c982f322120a6c15782ad054e421486990b120aa020418e827f05060f8c1f386df064309b413583b106330b8422942f380163cc476982c92162054c1f89085051a0a5c82a90d30e2e09b413582e705c20eac2298321093e45fa164c00b1e623b4c149829f210a4154040824a848f00dc0918106821f1cc40348037027602e605e88c48163442c0058f311da602e482a82a7051a0a7c151803b2212421485890d307e20fe43a08f931fc602c41768b41011243cc08781750256041a087c00b1e62140c288850b0591041e03181068163002c79880b920aa0a34842829f21620a9c88483f11f26018c15190d307f23f8c01d910b021e1c54874812b03be091c18282f302b2440c28e85c50162026a179c00b1e620a9c884871521d20a8c869829f21620a348428b5116de096c5b98429083e0e04960875b21e6142c5bc410f80163cc41f88f9300c60fe47f18741221604ac0ef8247060a043c50f83cb0be6245c04d85030ec2109c1b78b50848f0fe47f1800b1e62077c1f88f9302561d048c98281011243cc7c9800b1e62018c123815922061444083424786f2108c5a841758016077c798410fa2160fc47c9808921e61cc40058f3107f23f8c3a08305021e440c097851109d626d491a85c4821f002c79888170ec2140c09592a48173002c798814921a602e4842829b0526043a0a4c00b1e620aa4157810fa162442417481828173442c0058f311da602e485882ad021e4424881871704960fe4136808901023f8c1da8f931f7e04b40ec842d21e63f8c0058f310c7e25542eb8b50817302e4174826b243e1b7c37083ab168245dc0108281058a0f9c229410f80163cc47698147055a442438b824b07f209b4030808901023f8c1da90f31f263efc288803903b2041e27580bda3a2026a05cc3b1021d02d605b821b01a501c6390826c80173b4c0839055009e02f403e824700e24214960800b0e9a0a0c498826b0e42226c05e800b00e2421421092c080e302f40a4807080db19a431e400b817a01c429990e9020e4154027826d0e4244342ff824722121b7c133806d216214dc881800b02ea01f40908ed305560a5486990850b4e4b04141810b1fc60f8c1f3830505763e4c035845305e602d47b54071848e44240ba80bd00fa041c82a804f001601b48588071063209b4391872121d2443444d80b90bfe0acc30c8d84863301b485880bd00fa091c884810720aa013c18c80ae865f11a489b40b98bba20743a280b886330aac14a90d3210a107c96040b9a21242c405c82830631091e05e807d020e4154027806d21623b4c38b8539048a09b40579085085a091a0bac0bd00fa041c82a804f00163b4c28180af02ea442438b89ef0e7e09b435587610bba440c28c90e9018a49b41ec8691064f067488e4175820e4154281800b0a3e149419740bf837e05d205ec0bd21e60c9c88485130016048403690b10296055c7c98a33220502f605f810720aa013c7b580bd04da11a41fa40bda1e60c9c88485130e5602f40839055009e1c8c39090e9221a226c0219257134a47041d982871fc50fd605f806d226e0bfc1939109017a041c82a804f21620c64224844d00f609fc0578283083e0ffc37581bd23c90c9e05e90f3020e415400583270a0e1434197d0e92206174406243279da6041c82a8245210a013c38b826d017a002c03690b1064e3e4c03b814b015e091c7b580bf08d202f4879810720aa0ed41008fbf044e3f8c31f821b0c4e314a193d0f31da6041c82a8245210a1ce402780bd0016048403690b1060e4a941488fe3050e434a122c04f00f6092a0c1c71704d502fe05e90f3020e4154027826704d61c5c39080bf015e10b444d40bf820e415438b91090e561c8c87485070016048403690b100f601e403b90851fc63e4c18392a4817b43cc0839055009e002c03690b11da6140c05480bf21d20914881815102ae15047c98f6b2212010c05b80bd04ce09ac390910d24ae26948e084eb22160aac14a90d3210a0ec451840bd8e5643a47b58043020e4154027800b02420b1c05e826d0e42443492b89a5135247048ad83b301a63f8c10c821b24363efa05ecf6b21d2041c82a806d08d202f425a83b5221a3efc30c82270c0a060a05ec0bd2161091687980bf0016027c0839055009e01b48588ed30b56150c1258717210a09b412282478522434a122c0bf21d2140c0839055096a0ed48868fbf0e16011c1fa418383de2f4205fc00b024214f488180bf1f2601bc35b8622817f14fc884872b00da42c429e91030fd2041c82a804f00161c8c135826d08d212fc04f85030242052c7b582ff23ca02fc0b486b713ee27d44fc89392382240c1d985c91fc6156c0b684e31f7e17ec0f7821b007e060a083c06d2162041c122853f064d0916005824502a2440c083814b00da096410e90b11ed60b2c12385c7065d091e028806d0a6616743e08715132e091c93647c1a162440c88587d9221220742928cfc848b01b48588245065f0cbc7f1479b8bde480a122cf93020e01440058121035e01ac12291030d6e188c3cd91090e2a265c93686910f82143487989ef0bde31ea3e0c3c91ab11e6e03682a12161) (q (ReplayFast.packedGroup 6 0x2c4842800b1e62052414b90d2876300e429083cc829305247df4329945247120a4c149221202c4842800b05363cc20a4c0b1210a002c7988149051a41520a4c0910e76002c79880391f26018c38b8149216202644498891222244340f986030652026c48c891d22a645cc92b865d21d21ad419791028653002c0958f30829302c4842800b05263cc2058c00b1e623e4c03180b1216204b40a483b122120f9c86984a507f222447f1910d06523efc0ec829f20aa17e4281809b12322474301915322e6196492b862707790ca61d8910907ce434c05890b100163cc419486e180b20fd21f3c00b1e6202c415490b087c720b41c843bda1d214c487943b180163cc405882ad21610eae029885e865b1c8c02e81ce8643016439083bd04d90c665da84f117890796391805d09c505263e2800b1e623e4c05890b10122052488487ff22060794869831906420ca614f905486433b4c0488747143e0f8c141832d0652114c38b83b108e209a218cc1e521a60fe47f184a500163cc40968063002e02248798511053e41541d5871707ea09b404d8fbf07260edc48c891b02d6443449c8903030e170c2fd86050ab6138c87441e580160aa4798414980160ab479840b181221d1c7c9800b1e623b4c18f82830502008400b80b11002442415782a721a641541f383e30be6114c170876d058902c6048831f0e8e0a0c04490f3010a0a040058f3100c6052437087c30d5e122c46581e5221202c438b905505461f0486941e581220c7c3a38283002e0a040058f311da60abc15390d320aa0f8c25485f306320dea0a4c091063e1d1c14180850112005c140800b1e623b4c0a49109055e0a9c869905507ce0f8c1904149a1e63f8c0058f3100c602c43e090d30546079482a81491ed600dc05b812301361bf448b47c19fc643cc0058f31094a224c21384250c7e44441bf862703ce048460d8c03013623646c4891c8163002c79885030a1602c43b04135863a04d23adc3b704d9003e297800e8c471c5429d800e8b8f016c4f8400f80ae003a2cbc71505e508b62cb822c8aa7240c48d44a580163cc401a803b007241547df83f58e2e0de61da826c865f205c173c53b0ec10b262a9876e82eb1cfc3b0413582a60df205cc9e9122d02c638a90e88123442c0058f311da6024400b80350162442409a80b91ed6015c02a805321d241547df828d053e0a8c38790852162434c3a083f116820fe47c984a505da3f8c031817502d2440c097809b1232454c1e6416982b2205c1c04135826a42c4164816921d10b2638a809882d3002c2908f30826b002c798829f20aa017429090e8817302c48848035002e002c79880b921620a4c154829f0272421486990550e820fe402e8059143e3f8c8748fbf079601940ec816b0136245c48d808f120606e430f81352206463431390f2826b002c79881390fb2159c2e140b98162442401a801700163cc40b49085051a415402e805921d23efc1648169210a04d4879873300163cc403381f301710b2600581371e6104d60058f31026a04ec09191030b223e4a09ac2c900163cc4033813501350b2600581f31e6104d648c891722a64aa41648f930b22440c2b381348593002c7988067049702dc186810882d3002c79883f123263e4c1828063016e048c0b4809b2556245a0b4c00b1e62171c0058f3107f207ec86940b1806a005c00c800b1e620a6c15782ad054e421486990b120aa017402c805521d23efc7b58523016243cc03481691fc60fac13f8305063a3e4c05b812313c105a60058f3103b2043c12391031f260c740a9811e81631c040058f310a460a9c82a82ad21620abc869829b210a3b4c1fa85a70e9a3e4c7f18b4100c6048c0ec82e70762026c13489190e42454c4f9910c8123442c0058f311da602c47b582c9012241540b4910905360abc1568517210a434c858862321e505a604890550a06002c7988ed30e2e09b4135832f21a60aa414b90b1210a092c2fc808902d10cbe0058f31013242c41978293210a1d04210828082d3205c879851122050266281800b1e62145429390f322061cfc181409180163cc40488099012e140c7b58ed3054e0a3414f82a32212421485890d304a61d041f883f91f263f8c05b837921e6130404492c116820a0c4c883cb08860c1430f86ab021224cc91881b90c7a05a433b917a86f3002c28a8f308593002c79882c906f244241d59055051a0a8c84290d307f2171e0ef8fe28757002c7988ed30e2e09b41d58fe30eb6421414b85c721a51d6e042824a8b8f002c79883b503e63efa1d5c00b1e6207940ec90d3076a3efa1bcc00b1e620b2404a81d5006e3b4c14d82af055a0a9c84290d3216241541bc80230112021404090f31fc63e4c0ec80b709d63efc4d983b5114e099c0d182c70432034a1bcc5f316821b7c136826b07560b848bb845307ce09fa164c00b1e6200dc769837921e60b247c980630246026c48c8917114e4aa42e3910905360abc15682a7210a434c85890550c4702243a68b410be70b9c1d882668b8f002c7988123016e018c2e39055051a421404489e72325171e39f800b1e6200dc769871704d60b1c06b855b05e643a42b391030a6a1d8440b90b1052642142e2c08904950bce29884de8593002c798803707ea442416482f32162440c1f8813b210a0a34033829720aa) (ReplayFast.packedGroup 6 0x19fe16f8665982e0ea22b7ce331986356465d8a1112f2192465584670ac231b447789cb193a11fc3288be1085e12cc257833d090a31fc15c856f0d3630ac11c8b7906ee33041398799062115be2b08c6d0c9232ac23388ef0cfe356465d8e33198622844e58c9d08fe19445f0842f095e121463f82b91aa222d44598771109a25f4646896d12ea0e1404989430cca1adc2b74e339ab232ec2b08c6d1aa219246558467090e238425884af080e272c217842b193a2f846468385046a08fc0bf825b18562de41d1869b12560ddc4c188b518fe33044b98771180535663248cab08ce158471b8c2b04562f8411f8b7908ce38cc6ac8c7e9c671a4c2338c6d060a38ca71bc6930ac231b43248cab08ce08e45bc8d651c6736246e3c84b1165362663f88d111e623846608cc30ee616cc1a287990d4227144f74d6588ce3566477892a9423192465588ef1421300e15c834505b528464bf86491956119c2b08c6d14221dc43b988b511623304346869b106e32fc6158239046a2de45f08377180612ca508d14f129215846368d510c9232ac233897d142222cc346869b0d2632fc6158cbb046a23f45f08429191928462b08c6d0c9232ac233914f1aa225f44bf883718062f84508868d0d3632fc11a8c2a942315846368d510c9232ac2338a1113a232fa6a8c0c701a233e651e8c2a93a320dc4bf914f0c9232ac2b08c6d12fa101c6018be1046a30ac88b8177077227446464c03880e1db42148c9d191a0e1412d83a492fb12cc257833d090a25f416d49d198060e9c19e83850962120c64e46498c922de4893824313a131ee23988b498a723b43624a958d1e2a5260ec5510b0110de22b8c03133a127421c843718330b6c1d38c17925a25c2601d14f12fe300a324d28b197e08ec61586490ac2305c60c8cbb183711cc1154c1998da32fc6608645197a23641ac8c2b03aa2b14560869b08e628f4895911701da036c072839304b6062c65c803304ce30642d9809d000208340ac900b09fa222431f4c19958a2b040e1803301b628f260bc56118da305c60c8c7f08f20ae41a0864903aa4a2c65f823b225630ac2b08c6d0d72096c2098457093a26748a782d5018e28f260cd28b197e08ec6158a3d0c9207549458cbf0476305c895836f072630ac2b08c6d01ca099c1a8825b0d7223ac8054c17a51632fc11d869b1855303e08b87ab09fe168a4bec2b918fd1926248897d17c2090465f868f08e623b45f088b31276212c65e86491975300e16d843b074d2ed642688b2947f1c6493d49fd8ab22ed24f8c2772419274e23d88be935b104c8e345618ac226b465f89d32516449a4e9c9ad13a332fc4cc8c2a935b158411d8243185628e45bc48f791ee176436449998d1e23b44fe4561995627446158561197e08d411c8be116f223c61b888e9885e28fa303c483135915864748cc313a230ac655846311ea23c43468927198222d463f89c50f321e4c65c868711ea1a3445988371142084442689cb1276212c6468c9d197a32ec22e86a30bda21640c088c3148225244e9887f0442158430348e993a230ac6558463090e27c465f899911d20dc42578b79046210bc5f049f19956121c4e88c2b08c608e45bc837113e12746655869b13a1286647c89f493a32f445f08463105a2de411f8a11197d19864f787ef0cc2274450c4bd191de2f162318a5114592ede0738bb69787104c1af849c97831e644604bb781ba00ca5dac11322f12ec638d926c974b11c4476868d11650f861f091f5117d2da64768a289683067430b48f18d1a23c2566c74705012afe0408336952b1a9c2ec86c293f30a3483248f191e227e2549c8f10bd21b2253dc71d04d929b647a8a2c94ab1a3c4fe4a51947a1a6c17888b4947f23bc259492788c60d944934a3b8bde18ea51cc0eb147928d627d86f8946709cc1ef4a3186e628be47c8a2d885e12ca515c8fb14531a344fe4a1d833a0f0a50bc79913dd284647d89fd8d4e1b124fdc6a70bb61a3436349f98f1622d24fac42b096527ce24389f191ca12c24f7ca171181277e353868f11f61b124e8c9230add25f66158cab04662f82422c38504e621144be83109267228442c83851265272e24189ca939b120c23389cb884a12ba4e2c48118fd270665589bf88ce24aa4dcc44905f5266624388e90961257e0d0911692a322ec756493b8d4a1b12499d1f9118524ae1b58927890a12c248ec859117d24161c2809290bf217c2b648fd88b61a0c06888ab8302088242fc93b12991c863908268905b03ac8d5480180b6279220ec483083a44623f3c05904cd1f4638b82688f8309a413386df002e0a0a3b6c483084612ba37ed1d109d917ce300865d22e6011c4d583cc894b07d43008047228a13421dec717009e09aa194c2cf0a72071405742cf8a7227ba112c7152509052602981ab0426089433e40b182de0e4204cc5b7065102463028bb6801702c4048800b1e620044842828d01324152008c081002102660058f31052e0a6c14990d3221242c438b80991122224c0a485f311610526448910d0dc23efc301800b1e6207cc44991110162024402e90e9094a26ac8b9865d0d6a0b3a058c00b1e6202c48428149051a0ef402c9054894b002c798803d1122495c88643e7812625b416d43bd829202c4842800b1e620a3414b829b20aa434c1fa91088293)))) (q (q (ReplayFast.packedGroup 6 0xa0c3a085dd103921066d782931cc60a0c3a082ad1d450b9e222845105fe3f5c173844508a20bfc10a844b042e3f1c7f48fc110820ccc1298ab100652b7614f8db690833f045728215042e2b747f688411d9a0c24735839f84a60e7a420cadd15ca19ec10a8675042e15a42b58ff115de3af42cf8309098221047334ff18cf6085433a82171fd6094c01984c10b512bbe10a8217023e17742eb8ff300661b9457784df1fe13fce25f8af11fe31f347534fed95ba085410b8ddb1bba1f34184830b1b9a3704129811f006612fc57885dd1fa93f067f68fc11bb53fa67e382e7088a114417f867b042a112c33782170b0e162425f803304a60ccc56f8feb15ba3fb47f48dda9fdb0b2c1688e4e9fd73fac18583071cd93fae33d86750cde19e46f583091bf12b7e10b8ade9f8f0b9c222845105fe19ec10a844b0cde085c73f8dcf1d0238d47f582d30b0e162425f803304a60ccc72e8add061a37b456fc5d1023d0b9e222845105fe19ec10a866f042e2b7c73f8dcf1f8e38d47f585870b1212fc01982531cba1bb4372828f1cfa1ffc1734feb9c6a0b4c10a821715ca15a42b58e7b1cee12fc01982530dca397426f853d1fc70a346d54fc7888a114417f8fd695bf111422882ff08962b7c7e38feb06623f8a7f4cdcd1b82372418382cd15b93f8e56f867b042a19bc10b8fe905a22b741a58fd71f9a3fb40198aef0ffe161c7f14fed8cf619d42608af10ffe16827ebc215042e3f5a7f5cfc7088a114417f8adf0cf619bc2ca85871fc63fa66e68289052a37240c18dd89fc7085410b82d115ca3f542b491891cce0a240004fd784d60944371803295cb085410b8ae515ce00ca7eacfd50ad215946e94fd59bae15ac7504fd39f9a14fc7e7cfcf05120a7c6d44fcf9c620a4c6d34fcd9f9a0a8414a8e309f9b392c1448e689f8f111422882ff15be085410b8e6b1f8e00cc1288fcc9f8f111422882ff15be39ac7e38fcd8512393a7e3c6e304d53f160a8811e95bf19ec10a866f042e094c01984bf0dc6162456f8ddb1f8a09ac7274fc5897e3a94371874705962b9c2b38ebb05423b143ff829f0ec215046db4adf8cde19ec25f858915be0b345738fc71f8a3f261508dd89f8b19bc33d84bf0b120b345738fc71ba615946eb84450ffe2bc43f08fc51bc53f1e16684bf088a19bc2b585691d420a8475187ff15e21f847568fc5911a22da56fc6e3097e2b7c1688ae70ad609ac71d4adf84d6372256ec215042e2b7c56e80329f830b346e448518d2611b442849938c4a264c9354f8384863e0a3c3c3b704d11dee3bd87870df13efe26284c10c753eae38d87190c253ea647584730d363de445a883f10a51dae3b5867c9f4f095412983309f4328f40298ed09f3f08ec1208b4e9f3b17bc30a4f9585820cda429c7850ef21be2423c84710a61be221ac71f0b8e49b4079822e85bf19dc339863c85b30b7c21a82d88dab1aac36a85a89f27173c92a4f878d4232da7c2cb771f0708e46144f818ff249ea7bfc51d0a363cba7bed0e51e4a14a48734f7b822e13f42d14f7988e622ca63dc69b18f53b4634d8ed09eef21c42458f758d5e232a7b9c19507893dc621f84431e8d3ce622b83411e713dbe34d847311d622ca7b5c69b08e623ac45a4f4f8d3644a27a5c6ab09fa18ea7a4c48d067321bc35688ca866b0ce422483348f431aac0df863c832f065c3d04ac188d62b027a3c1190f660dbc19b4f4591c63cf64379220802721bc0094f3b867e3ce615c82da9e63065c30a4ee58386083276ac0ed14793b4623991169cb3031c49d4e4d88e6393451e4e5586a224ea726c57b2351392607682289c8b1d2c1404e41867e24ea71ec771198538de2598e33890a0df26c4c42f1ab323bc2574d5188b60d5412d82de99f325dc4b648fb885e23ea2b0c42f0ac1330e23388b491f723ec2574cc184b60e8a65dc461085212ba65cc34505721dcc06882da993b0ae41398310991b24b41d24c7f890e23842574c6d8ab245e2561c48506d612aa560c195044d27462d989ee938b1c7413546ef8dd21bba418c345142d02c641880b09383024c4b682d692fb21341e0493b88b60e14205825b0746305c16f49338e3a09a247ac8711195230e139830e8c9311944e5457191ca458a2b0c465095d02562b08c6d012a117c615845b191a1a6c3248cab225623d465f8571118632e42158467096612ac2428d8891eb119c47a8bb491871584636809508be30ac22d8c8d0d3619246558467225615c411f8cb916f20dac6c48bb4812b192465588ef012915c63248cab046a08fc6158b790adf03b48a64095812a32fc2b786491956119c34b88b31096272c4268cbb193a32341c288c3198611fc328857117c231fc21790209187121c257842f0ca22f822b8c56118da0ae404a8cbf0ade1924655846723521e2466087710d2e22cc45086a111a61e644608a4113a220ac063821119f102562b786491956119c8d4878919821a5c459878f0ee215846368ac5158215c4661809518fe271415c897d139624ec4268c9d197a323435188591266230c1088a411856453c8a680c7180502566558467138212142578467116624ec5bc846718da272c426842f191a09a45f081cd0166096c56180951dc915be3248cab197215bc5158cbe918731fc4e2897d11852846242836d096125f63cc92271981) (q (ReplayFast.packedGroup 6 0x393c387824d009a383c25c8035042602dc093806f04362d7c06980a3124224a45e587c712b605e413047e1816a0b9c3848db7009e1f847274841827a04160eb81048fc319d433c8289053a0a847358e911d8a169c1e9863d059d1c2605a844508a20bfc38482ad1d891c2614f8e4f0e2e0a4c15482691cd63a443a083ed8842287a13ac05d00a22b7472740b585ce111422882ff0cf619bc1f682750fc20b4442080510b1202d405287091d9a255c7508fd502822e324abc54105423a8a384c2d10ad62e341a4836119be1ecc68240b58cde0144026867b0b121f8416880b50ad633dc5778fe90a3238242c78e0a816b19e43378051009a185416880351d9a381c05a8ea11faa050467b8cff171a194c0518bf0816b1c2412682d10b1e3a7c1508ea3016a098414e83a11d12224475440b58976255c4ac915b016a16546f880b7024e01bc0698b8f02f61f1a05ac12102a202d46f84841888a114417f82e707da09d43f08ae5108215ac7668daf13fe339a420c27507da0b9c222845105fe1f845718ae50b1e36c416880351fd23b346d7805b1b4621044ac915b1fda16546d04fed816e049c06b4fe98cf619bc26385070b1233da572c2e707da09d4222845105fe1f84571867b0cde3fa4263856b0b122b927f4cecd1b5e14ec673c2a11b692b9617383ed04ea111422882ff0fc22b8c16885951b42049c0ae8b8c95c70b44222845105fe19ec33785871b6615a40a08ae490831c241688261053a0a841d08dad1b6a22446dd47e18cf619bc6cf8051009e01342c48fc11b920a846ec88410fc23f546e18dd3121f19bc33c86150c0233fa3f0cdc31ba619bc33c85410ffe163c6ea888d1bc618543f085070c023612420cdc31b92374c222866f089e19e46ef83c70c36243a13ac27507da0ab46ec873b1bb2111422882ff05260a7c1548dcd1b92374450f8717084209a213ac3ed05ce21045718ce704ea0ab42ca8df484eb0ab413a8ea300ba3abe14f8e4a84eb04e4285827499cf163c1568eb095c719ec3378587108204e4168808d088a114417f8ae315cb059c5c64ae38ad20ab475c4841853e2102504c5150a4e3aba4ffc55b0c1a11148d9485d912222da420c841011a3f3c222845105fe19bc38b82a910ba1e1c45b485d85263982420c2a907da1cec09c82d105ce111422882ff042a085c0088283143e21748c487d110821e9c2fc84210a0637bc74482758ad609d242ec73b143e111422882ff0cea19e471c83f90a5a385c72b863d0c52079c2138bf29083007c222844f00b21c5c3e891d9103a210c1e1481d889e19e42968a0887db0b9c00e801f088a114417f867b0cea112c337844f0cf2445440e833307da0a7c15682a913fe21047288ec710ba3a4a4ffc44f0cf237246ec8dd110bb1c5c3a0852d15c92106337867b05ce19d433c911508a2112c40e833307da0a7c15682a910ba162419b8035003a007c22282ff027227fc571856b10812b8e1688119171927fe4ff8ea30e0e253c2b5850b140f28148c091c493ff1cc425d82d10eca1d045038e391d121c5c383894f0ad61be44ff8ae3104a23fa503c741089e19e41fc852d140e1c5c572c6f914131e1c41a4a078cea139433c86431c76385c72b856b0c56340242ec01d003e113c33c805d1c96281c71c43ed88a2112c40e83330cde19d433d8679222a0b9c00e801f089e0fb442e84c71d9a0a8414e8db51b5a281e3a087150a5a1be4448883490bb0fb46cf82d1088a114417f82e70896207419b8ae50f9a1d94182867b0cde16246d7894f0ad627fc5048119171a21747e343ed88a2112c40e833702320b9c0278fc10cde19ec0288589088a114417f844b103a0ccc57282130cea19e41f68ecd1ba60a8414e8ea31d120f4c1fc8eab1c4218f43148c411a0203345c843ed88a2112c40e82e7009e3f04337867b00a2162402687cd0eca0ccc1828035088a0bfc33a867907da37244a7856b13fe2e3450481410f3e0004398916f17650fb63e684450cde113c33c82a1053a0fb42b58dd91b8637444488ddf0c2e0f1c487c6050742339a1f6c7070eca084c61e877513fe28145038a092302243c3cf84d304c21c943978181143e38141f68e1495cb19ec109866f1bba36e41688051009a16247538e110ad62b927e3c4510896367c6d8814122de36ca766cecd00ba01446d34ecd9b5e013c71d493f927e284a75ec3eb2465210674f85911fa907c610a81d503e2076471c8e1707d6072240ec841103a3af47664fc580b637fa766cda71f9e0ab414187411c953af640e88411f9e0a7c15082830e8236d240ec841103a372415082891bb2464c6e64ab1842e3f1240ec66f0cf60b9c0288589088a114417f884115623f0402887cd1d7a38ec2b58cdf1a0a0c241a48e31103a2e3275ec05105420a2475e856b1d46464c7314ebd85121c2402687cd0eca00d41098cdf187a1dd46828349140e2e3448780a3103a09845f8817d1c012ac672882a105122ac2577c21315c92106173844508a20bfc33d8215042619bc10b918900b216244208ea71bba38442b582d115cb086c61e4ab19cda464c76348418cde19ec10b821523121624173804f006a111422882ff1082367c1498dcd05061d041568dd890831f3416888410ad61c1c4a78cdf1a0a2814184834923022e348e2881d1b5214742ee8e66903b) (ReplayFast.packedGroup 6 0xc840ce8e1d1f7e3a0c31385ff166909d60208e7d1b9e017c10a8213042e09d426a89e10e123a1431b8e1d12b228dc1e982031cba380c10d89ff0066130455486271cf127fe12889fe946f017c0208e7d09aa278404a8dcf04ea1c247428637042a085c6d58207146e00cc372837895c7175c0b34a37897e13042a449599b9e010473e827500be13544f087091d0a18dc33a86790c761bf627880948c6f075410a820107de36ac0e98037026e187c31b8e790e5601a437e809a8e1339f410a86750cf2085c42b8959084e074c31c84c10e11256642b8e7d042a19d433c82171c3a18f431489590e12075425f84c11cee39e42a480731326080c3008e0292b3085410b8b25164e00ca26ac275008239f433a867909aa39742968e8515c6387431e89590a06144c4ca8e7892b318a44ac8dab014e02524acc959042a085c1538e352312016473b8e030762450c51b4ae3842a19d433c8a8f87d6074c2d3863884eb010473e805f042a09d40e581c907d60fbc72e84d50cf22784917809484eb085410b8e1d04ea2a3425f8ae30066094c72e4a8d842a19bc33c82171cee2b9470186150c0207745478a8d00652b9610a82130cde19e40d28fd103452b8e0208e7d042a085c8c489ff851e38d24f0c5030a3e149473b8e7b12d31c6c4874275808239f46e7827509aa3972484c0511ced1356147829b1c6a013c6d542759c3a39f413a8051009a0f4c4b48e771c063a144d5851f0c020774314890884eb135473c8e7d1c3a114433a844b0cf236ac0f389e10a5a3a1431e8629132a15342eb916f04ea2d624f0c05d12ab0a9c71a44d5806a387473e82130cea19e4272872b0a26189c1d980730c7626cc4dd9153123e25a46d581e712aa2f4c04d854909aa0334608496980a2013473b89451c05256e228844b22dd256638087031cee017471a495784c60be2494c06900ce019473c8e5d0b4e38721bcc2af054e39d41bc8e3492430abc6d5490f8aee137a384c03304a2094c05ace35051e3972020cdcf00be19ec10a866f042e02d40208033097e39dc3848e7b0b06159c25f8e770cde19e448788a51d06184c2ff8b2c921f39ec33a866f1d0e1b0435a8b2e8e13373c10b8215016a0104019817900be1c4440487090ec11f862ff89928e13130473c85411b5601a425f8e770a0e010c3f087071cea07ec47f4707898239e425f8e770cea19bc33c889111163a0c3098e850c7217fc3128b34808302d40bc805f0e2219d433787071b56010473c85390ec2201c4048e870d8239ec35a8ad0808302d40bc805f0e220104281850d0ec2202473d40418e0e36ac6e782511c6a01041298e5d016a017c3888709134a0a2c73a890f1cee495c4488e82921f19bc33c853f112249b415986168e13094c72e80750e72094471a821523820ecc93584ed1c3a3a1430f81d307de0a2c73a470784a238d4129828d1cb905e610a8217250502d602f87111b9e1144222844b006a02d473b81791b56148438388090e12243c373873b0e821cfc39e87951cba0ccc73c8e8505f2019c13a83f700b226ec701891f03e6026a487cdab1cee148440487110ec214d473c80690fc207dc47fc13701351f862908919122e454c8e0927107ee3a0c4418e848e13202438887090fab172c3b0470988a2112c39d87410e7e3a0472e83331cf2019c13a8adf1bda02dc18689e08e0f02d473b81791b56148401a801d003e017c3888dcf1cf646fc2b382e70e0e1d9c37c8825107e3a0c38589688e0f1c1c73b84b90e2219bc22786791d021d7c384888d110e3a0c30988351d0a1c2c2ff9257104e1be43978b2b134a1d8c47f47099cf619d43378e870d821ad43ea8d908e0f39ec38886750cde1d844038e870d821ad46be42e78cf619d439d873f0b3d05e605a805f1cee013c0268e03088a114417c8dcf042619bc33c86010c2a0b9c73d91bf0ace14640bc8c591af6032c0528bb885cf1c4433a8679101215043b0873f0e7a39e474286390a0e18946c040b580be373c228844500ba0be405a4275842e0484091811f1bd902d602d8e0300a236ac0f980b500a236ac388850309aa14ec2988e7b1cf2043c9228e80816b01446d5805b0cde19e405a85771a62183205ace7b0a4e025202fc451088a0bfc17380b51cfe373c02f8e7700a236ac02d8e0303e6017471a82d3042619d433c82a705460a3413a8e7d1cea397429683f90e823a1431e8e1d143e18a46208bf31a0e060420f8ce884eb01446d5805d1c6a016c33786790c2e0a9c1518e7d112239d202fc0b51b9e39fc17380350cf6084c3378679098e1c1c2b5858900be0b4c71a804f00b236ac70186150a4207cc1d88601135e316448f80cb01362ee4034806700c639e472e810b1bd9017e337867b098e162405a8dcf1cfe15ac173844508a20bfc02f80591c06131c487405f8cde19ec2638589016a373c73f856b05ce00d4222845105fe38d40bc8dab00be09d46d58e35054639d213ac56b0e0e09d40ea81ff1c3a1484032813714ce471213ac56b17e20a3472e8bf903ce38720bcc213187a013410d8e02816b0b9c222845105fe19ec33780b51bb609d42c48ea50e1236dc0278fc11c9e1f840bc80a504c23aec2a082a11d8909860a08567171905e675981791bee098475d85670a0a33da130c21302a2141c5c58c3b019a33da0bcceb3009e))) (q (ReplayFast.packedGroup 6 0x36b412891890dc2160c6d78da30c2a159c30087d5066636e41848d268fab1c4422786790ece1be4448888b1069133e20d81df008219ec10a866f0cf2085c0a3829305523f3c6e68e671cc2462437085831cc6185470085670c02059c5dc441b87a61f520efc04107a6133c6da81df08a2106c2258591066e0a4c1ec8e6883bf0f4c2678db50082376420d8451042a112c10b8eb113160ccc3eb8ec71d621cc46da8139006e3a8c2858069118a0aa44dd8e8f123e026c0ea81eb03be38345fc8e2695bf0aa47474a6f9d7a389a4c5c3d3099e36d420d8ec71bb201044c58ea30a161f746fa8b250129262e0208215042e1f5e8c48eae8fab36d44c58040899f106c020805f08a2111438888090faa0be42678d9f15be29bc6d88db90e62085c10a91891b5e010c228844508961d8428187dd1b422c941998a1f07962cb46de84e1110e222c43b8da51b7e12b46d686270fae125c6ba4b2d8ec2140c31288611b7622441908dad160e368a56fcdb9042e08548c4845108961d0439f873d02f236a419980590612368c6de8db11b5e19d433786790c72185430086251a51133e267841b0cf619d456f873f0b512b7e267841b00be20243888b2b14df14d43b044cf842e085422284510faa0be48c4859113fe164410b8215088a11443ea82f9231228dc20d80410896025459283330e8229bc267806900ca388c3048aa985523a2a267c4cf122e47045548ea71d3e1cc493583b31d5613847104aa9899e245c8e0891922a649c475b927124d63b5c76d873109c20ecc7164a6f8e82287c10a86750896113c33c889111060c841ff8639041e072a51bc037007a374a267c143099d200630089928fab017c02088010faa050c20d805f146e172c404871108a2112c53783330e821d82537c41b00be28dc404804115522b7c5378b8706aa2e7a595c67b0cea16a2554ca3715be0572537d1931fd528de222866f146e22cc4498a3700be20043ea804114d62c9a51bc05f10021f5420d804108a2112c5378aa9164a0ccc51b8891164f0a7c1548e38964b085c2eb811e955329bc29a8675083619ec2d44a6f80be202438887950dce1d82400c7110cde19e42bb853b100234c426d47d58836017c0208daf1b7220243888451089619bc33c87d5146e36a4199830914de1e1c3708dbb1b46186c3028ce106aa34aa537c809146e36a41848a6f114a29aa537cdad088a112c6df84ad0fae125c6904a6b888a113c3e88fd700b20f0a51bc445089e1d043e88fd7143e213402c842107851f566d384450cde0a746d6863791262244459441b80be1fe420d86370e221f547c049ff8a2a148474f481d807600dc6e447d58e761f5231bc05f08360f4c0208db50ece0a4c14f82a91cd2392c74782530e8e1c747eb881d003e1be220dc05f07a6114422282f908361fe438e8637042e08548c4858f13c3152404a498b852639a24acc0b72499106e39d841b00be1d9c222845105f21c74128866f13162564459883f109a1be400f826c92b3163c33c86750c721cec10b8215088a114417c918900be1c7412887f90ece0104337844f111a184c41a86f911ba27842ca85f912b2175c2e98a7314de191453549e188a2112c3e185950661262e222866f0e53221c44188b2883701041e9805f0ece1fe4222845105f21c7431b8217042a4624128866f0cf236bc6da873b0b1e36c420d80330df201641318da30c2a18044f08da900ea1ca46d882130cea19e46de8639131527866d882130cea19e450f801110d636846de863900de262e31289931a8e05f462e441b8b1e36c439d8217042a46246d7871d0ff21114225866f0cf2007c4f08da9143e09b40088421072636846d6806f0836221c4418dbf095a184c6dd84970bfe2c5220dcdad079636c410a86750896113c33c8dbd0c720ffc312926b03962d144db81d506be262c20d49e1803e36c438e87f90cea19e413687291b7a18e43128b4506be0a4458b842b1b591ca644582911b5918de10b82152312140c2c787090c6e36d2384c5030e12142c31b8eb08e13140c75186378e761d821e9c05f08a20854222821707a62784394870923120be431b47098b1e27dc29185170e1127de6d885091b5d1ca61e98041042a085c29491890e521d4a4f0c3d3042a085c4f089f7231214a64ff85230a523a824ffcdb30a3636ba4fbc041055a1d4a4f0c041055a27843a9804093c30f4c0208451042a112c10b91890e5236bc2848db10b220cdc14a83d91b5118de38d8636828f051c09c8dd692b304b409c8dc0924319ec33a859e9213175c04a47dd816e049c3ee47d380de49321e9c041042a085c1e987291b5e46243a9c2a11b4d1ca615680408e13163c74f46378aee3e021e9c3d3008113b603484ec87a70ab41e944d5842a084c02c81a487a70aac3808d9f1b5a010c15082951b4e36a41e9894524ae368c1908dba87a714b46de8729134a454c8e089f70ea61f4c3f48db91b661d1c3048da50766163c6d842758ece4762020c0411cfa09d473a8921008239f413a8e7507a6094426a43d3808239f413a8dcf0c6e0f4c73a4637808239f402f80950a3e24244f043d383f2085410b83d314fe00cc02784d5854a38d21e9c215042619bc33c8217014e00cc25f86e31cee0a9471a826d07a6380c30a821b0c022a9a1e9c4c11cf212fc73b867503fa) (q (ReplayFast.packedGroup 6 0x5ec2b382931cc505ee6ea8dcd0e7205ea0dac215042e20748c48a3682f701a44628293053e0aa44dd8dcd1b92374448f86e107f2026c6e181d91b890586003855b00820f4c0ef80d50192017c33d8451042a111433a82171b3e159c6d7918905f2106a003c05f00820f4c0ef80d5019219ec10a86750cde085c0bd8d9f1b6205040b08da72312160c6d780430a0a248492582c70b42001c3f58dbf114a36ec38591c5134a470436d80111b51001e28280430b8626144e48007114e035a0b0c04102f6367c0a080d51b620f4c0ef80c908a2111433a867904b20b2c17c829d1f9e36b43a0828307f214b46d286431b7a18ac5c8811902c105ee0ef80d5141201040ef814707a603540648215042e05ec6ea806905260a7c6e68dc92312144451b8dd30f8a1f920bdc041053e05ec01b804103be051c1e980d5019219ec2288215088a19d43378679042e06d417c8bb300d20aa47e78b270aa6094c1fc852d1376385c3218e57123e18ac04d8ae91a0207c40198fc5237d06d602081df028e0f4c06a80c9099a00dc14982a91cca3a2c3a08a1f07f21b841e58e23036a3822266c1df0082051c1e980d5019213344da890305260aa42fc44ed9d4e13b46f845f98b861fac33d86750b3e16840088e61112639ca266c1df02f601040a383d301aa032402f82a9099913b60088e62899b01a410b8215231200dc26684ed0bf21b6c46290011cc517e63708069042e08548c483f90a221f143fa89851d4e381c71081d9021d13b603489af123e026c4d4890309d914462a285f889db170432684e8899b01a410b8215231200dc74482931cc2144448c89c9013613344d4915b1fda37bc00887d71d2513360ea8217042a462474491c5099a1b342fd84ed09aa187c70281cb03b2387a288d153142905ee02081df00be0f4c06a80c9059605ec48b91c10e4a14442a947d78fb2170a2a9c67b0cea19bc33c8bb31c7201a42a983f90a5a385c32f8e568e4b0aa402045538db638c2288c2c70cf6085433a866f042e46242c1841ba496167a0bdc04103be0f4c06a80c902f601a403380651cca388c1fc8aa882f70104165803703be051c1e980d50192026c14982a902f6399471f8e8b07f21b8471181d91c1105ee020835505520a4c16581df028e0f4c06a80c900be085410b85c3138e470446287250e6205ec25f91891c62394418c8e3882f7010416582c707a6077c06a80c900be19ec3378583249607cc7288e930dc23842085c3f91c55032633d8215042619bc10b8dd91b6a3ae47588037028e144425d80690216106c1658e4b04a246242c185471d46314458f8b23019200cc02c8e0d02f6246404d8293055207540ec8e6914de3a3a0bdd153120205ec266441b9bb236d475c8eb1028e042c0348511006e19ec10a82130cde085c14f8e4b04a246242c185471d46314467b8b23006601641318e0d1a7605f40c0809b10c61332085c215042e159c3eb8ea281ab0f4c0208215042e042c6da87d700820f4c0ef810b1d72035476387d91b6a051c6ec8217042a130420d8253006600d4751851d0ace0a7c72580591c1a29642a98e2694b3169c56f455380ca07642a941b580ca05ac0ec809b122e023c0da40d58082077c1e9810b1b6a051c75c8dd9042e0854260841b04a600cc33d82130cde03542c18ea30ace0a7c72580591c1a00440b0821b16cd1fde41f88b281ab017c3b383d30216376410b82150982106c12980330e9a077c0208451088a19bc38d918923b20be4725824d059603543ca87f7035a113c33c849681ab016c7068db5028e376401a82130ab613642ce81611bea2e3c5af8a5900c602dc7f6817b01a9042e20d805f0216133e38884c10ece47642278679258221ac24bc83f10690c6612987d48217017c10b82150982106c1298033006a13940ef80410cf6114433a844b0cde19e42678583092e169c1ec92c10a5a0cdc31e899102162cb40a383191c4a3b04314895183ce109c5ac43198a0619d433c863d0896233c5978ea71d5638843ec862906322f1c4038950965f19d433c863d0a06112c33a88cf165e378476c8e2f0ace1f6403281e70aa7170c2a9809a965f140c59785671bba37143ec862906322f1c40388bb1bc52cbe5dd86291c561f643af8bbe965b19d433c863d0cf619bc2c18d9f1b6636bc6d28fc71b7a159c3148bba892f133c24b81df165a36cc28c8dae965b14842938ea0892f02543af804103be2cb433d866f099e160c222867508962cbc25686c1092e0aa47468e931d123a6c2b387d90d6a364224bc66f0cea1b046eb8ddd1ba2378c3ec84970d6a35da597cb2d00822cbc1548dd0965f2cb40ef8041165e0aa47464b2f8082077c596867b0cde133c2c18b2f05523a22597c56700822cbc3ec82a91d252cbe020866f0cf2223430982a91b1e17fc74a4b2d812a19ec0ef866f099e160c20d80411b3e36cc6dc8daf02821f642b3875f177e042c0b04b2590ee0ffa267c531099e02524c5c88b0c79133e02081df00be106c2228451042e08548c482f9099e085c10a91890a4e0a7c00044cf8cea19ec29885a5132a085c10a84c104a600cc263874d1b3e36cc6dc8ecd02820b2c1ec92c1044a04644038f4510ee36fc5ca88bb1b79106e2678da903be36cc6cf841b0e7e017c26080410cf6114410a844b0cde19e410b82911f9e) (ReplayFast.packedGroup 6 0x1f52277c00707ea36840408da91b560a546da44cf8a2636c2266cda51b5236c433a844b089e19e46de84050c8618ac1ed8d1687eb001c1fa8db11b5602246d483070896040c2288331020601040ae8b7087eb040c6cf8dab0082001c00b84510426112c0ae841d010a36a4198830716c23f3c14a8291043636d46d683f51b45107627286750cf2369431d8a8a88371d9c3a3844b089e1c4418c91d910d60ffa1f6c7110ec104f643786388083001c0208dcf026e04946d580771bd901060a1813d0262367c03b8dc0800f017c00380c9020a0102173cf8517590aae04a81b58556147c0da42ab9d3e144c75141b58a0e3ac20b0c6e30dca00ca082c71b00a214f4487404182c201040da800705560134027810502c2032402082a11b9237fc173844508a2001c02782f9008204f410d8095014a0fb2173cfcd05ce256c1ec43ed8192010402f84450426112c2668b5f101a0d442588b64855705840038041042a085c01986e3055602ac52b835d099e2af2165c62716690aae0828041042e0854019829505561b8c260817902c20324003805f08a21114225815108360b2c2f385e501520be4136841d09da0fb42558a7f046608d465943ed8cde19e425a83b50c260fb43008ac887db0fb470044ed9ba63a2410d83b51c0d106e14a82ab02f202bc04a82e704da13b42848e6308363a22276ce6508363a2a173c2a105ce142471f44cf82f21114225913d0c0e09b450f8fcc8837107c50f42cb8de21b8c2f385df0f29041600382cb07a60412165c161008206d612882531f9904160b08dd90192001c020805f08a208542228213042e06d43fc85951bea106c20e82f91c9604141658e0d153a0134019441d88a20854109844b042e1c74027826d02f200cc556834b06be2a7c5518331083a287a082c1271f9a392c3a3829d020a3a3c3048e26899b001c0208451042a1114109821716da293c1aa803316be013c17c441b8b2a37d409387f9042a1114225821704363834026803309823ac420d8a7501560d7c10184ab14c9106e0268ea3042a084c3378679083606942fe81a2883702a4130c507012906d60b080070082017c0da841b08a2112c19b8260883705846ec80c9000e010410a8213042e054420d8033015a172c2ea8a5706c22ab40668b308837001c064815102c237640208451088a013c02682f91c963834165813d042613ba130c0c9000e19ec33a8ab107b216a20dacec71d46114410a844b0cde19e410b8e6906660c247e682910e3a013c1368e8f006612d41da8ec90c3638343028af682c30324003805f0cf6114433a844b0e2220242a087610e761d0439f8333156216a206ac8ef0961032602f80d5019205840da82611d7106d600380d502c203243a3804100be287c0da871d009e09b415584211d1906d60b081b50081058600380d504a60f4c20d84cf02c2143c28d8e9e82c3133c20d80d501921d1c1418305008205840a08797000e094c1e98271099a3a7c276872b00de2562266c217042a035412984cd00660104064801102c2050433d866f000e0f4c2c1856702c629a2266c04108361fa402f80d5000e094c1e980c904c205840a089610999133e020841b00be0354003825307a60324130801102c2085410b84c10066013c02684cd036226a48ad82a11bd2282c6ff44cd809e0b9a20dc05f01aa19ec337800704a60f4c2c180c904c20044020816108a2085422282171d46159c14284c10066013c02682f91c9638341658aee84c3004433d867504c1058606a80c900be19ec33a801102c23764130c4cf0b41058602080d50192004400382530cf6085433a821702c2013c0efc033098216820b0c2a11b9103260b0800701aa094c0208215042e032475c8921098200cc02781b585420002064c00701aa094c33d82150cea085c064804f03690326020800701aa0584064867b0cde094c1e9858308a2111422582f912420f6419b81df05ce046413042e79d460a8471d41b5806613042cf40c9858e05ec06481b482f7013c7eb40c984a60f4c0bd80c90a3637641658e4a8193094c1e9817b042a085c064841b098200cc01a81df02820b2c2b38e4b13da3bc20efcfc91b91058633d800701aa114433a844b0e820a0c50f833702c2167a0dacdd7059600020bdc17b1ba50586225844f059e14e44c68427038a2c9206ac0070082017c2288445089619bc06a816105f206d40ef833312423f3438882e7059e14e43b0922b100e12c4266850586a23192266c67b0cde2bcc68d8d1f07a616b42c18d1c83bf01040b081de883719ec33a866f0cf237541658bb2836b05840208fcd036a017c020800702c2111422882f91f9a0b9c388844b124214e41a3833f0ec2201c2588c6a87a7085410b84bf00a200ca0f8c8dd1165077e7e681b580be1114228816105f2001c38882e724961fd48df853f0ec105ee1658e3a82c3035410b821504a2001c02780330cea19bc36186b715a5051e128804f006503567338dd7000e010410a82130cde19e410b829505120a4475c80011d1a09448c4804f0dc212d40198ea11c163afc30d860504362a9a064c4e51241001e0ef80071b660354020867b0cea167c2d082930022399a003c05f00820f4c0ef80d501921c4433d8451042a111433a8217000e156c0b08147036a167c2d087f524960be48c487090022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc6ed8b5d0436383c1018e9107f60922112c1b11d4a004475d8121025204946ed41eb843e06bc04b8103011a022c0d88ea500223aec0f5880d0e7e205c11248fb8b8e22da0f5c21f03d639aa10fc09503623a9404b801700223aec044807b1d6636dc28b8ec50c461c543a0832f08a2111473f82ff053e060c72741b1812a025c00b8027036236dc291850b1d8a3acc2c58e6b043e025c01380170b1639ac39f80111d7607ac389c717060506c604b807d0a0e3aca04bc0971d8a06c4752851f012915e610b811f063a39ac14d828f1b6e013c72741b1812e3b1410b82152312393c25f81b10066094c1478e6a8363085c10a91891c9e025c7628051054e36da094c0570af247aa04bc0111d7604a404b80d91b6d025e09480971cd60a4c1468e7f1c9e01541748fd6812f004475d81290c463a942288445089619bc22786790e820a0c0d884c122de162c40b815900aa014c3b08e4f1c1e1c4c76783c70c360e843028d3d012e2e820d8c0111d7604a43118ea503623aca28dc50b118904a628d8eb300223aec2c884c1025236dc39f805f102e08947528521012904a602f881708a21114225815b0166051c09483010bd623ec1c0451b812a017c27285891cd6004475d805f0a3636dc0ad85bf0a0e3a9228dc215042e142c28d8ea48b1319ec33a83f124d216a228dd189043f0a3472741b18a160252094c8170cf6114410a8445089619bc10b858923121c5419783010e761d0419d837c81b3055c60640118cf619d42d581b10b4203646ed812900ae12fc0088e4f0b1639ac10f82891cfd087e28d812901b2376c02b821f0a66085c10a84bf00fa00cc37285ab036219d433d85a512a61494762451b8252087c2998094843f36dc10f851a921f3b3c4418ed28a3706c428d458b842a085c1298089006504a60d881290a3719d433d85ab0b4104a600885ab0cde19ec2c080d91bb604a428d821f1b6d146e22884450426085c025815505f603fa10fc1b10022393c2d5867b0cea0a7c1468e7f1cd6022410f41298b5619bc33d85810362004472780d91bb611442228675025247ac17d8017009636dc1468e6b043f26c42d241b18022393c06c8ddb0b5619ec3378217043e39fc0a6851b010606c408f8581063a47ac735804b0b15146e06c8ddb043e39fc0a680111c9e16ac42e80771b6e020428d485d8cf619d410b811f064a167a0d8c0d91bb6015c2d5821f1cfe053409480111c9e085c041811f02f20c741b48e6b044a06c210fc0111c9e03646ed85ab08a2111419e82fb0252052c56e41298cf6084c337821701fa03dc02b8580802303646ed85ab0cf60854109866f042e01540088e6b025246242c091eb01fe0ba473f885d0296087a42ec0d91bb6085c02a85ab0cf6085409482510066147626091de825304a42d5867b0cea168406c8ddb00aa084c10b851d1cfe053417480f68a3b01dc6db8011052639aa10fc2931b6d04a603e8db7002239ac06c8ddb0b5604a417481eb852639fa008c5ab0cf619d48dd80108253015433d82130cde085c07f81db0b01004606c8ddb00aa09442d5867b042a19d410b80330982168406c8ddb042e01542d5867b042a094401984c10cea00442cf40d98b56031c0948df703d6036473580810fd2017a0f5c85d043e36dc2d5867b0cde031c2c385030a3a031475240d9843e36dc033827110ba00dc09d81291bee0a5c4068e910dc2383c06c808300fe3acc71481d90136245c8e0865f11163b4a06cc85d0dc2383c38b821f1b6e00dc09d8215042e46247528567043607ac04d891922a6229c04880d91d9e0b1c3c3485d843e36dc727885d10c70a9c76247e9863a02044d887e890bb04a46fb80c710ba39ac1f88081000d2176727821f0b170a346db451b851a39aa10fc1291bee16ac33d866f018e161c33a8077043e017c192831d029e39ac2cf84c1121e3a942b381471c9e0a3c76285190b16243c752866f0cf20134707851b0c2a3f2a28dc53903630a3c7624147842a085c0a341298a3616ac33d866f018e161c42e8db70cea040c2d0890f1d4a159c09485030a723b1482081b08a3716ac33d866f018e161c42e8db70cea040c2d0890f1d4a159c03e805f098216944318e6b042a11142278679042e146c019804d009e383c727828f1d8a254c3898ecf078e186c1d086051a85146e3728b2112a6146c762490f80fa01441e985330dca137a431c85d1b6e040c2d5867b018e19d403d805f1c8e169242ec1030b5619ec063867510ba218c8dc800690c7217408185ab0cf619d42d281030b5619ec33a831f0bfa168242ece6b052e203474884450cde2172406ce6b05363b1209fc13f05cd087e10b8077043e017a3f4c67b0cea17f42cf4553851e369a173c2130aa6084c17347e59d0e0a4c73947d99d020a4c73647d79cfa145c73c4725820a01f40da4709842a085c04a80a5015200cc366c2130c0f181c5508a7904822aaa303cabb046629f22fec08907b117e64b9899e8bcb39441538ec68aa72d7411d8b808a23144472e82ad1cd11446149829b1cf913be6928d69068e39741398d54899b19ec33a85a487eb0aa47304309800e005c6d583f51b420204277844508a20c2417f81831f9d0c26277800707ea3684041808100fe36a46d5845108960a446d6850f1b720ccc184888b0999143e01280270e76) (ReplayFast.packedGroup 6 0x56c2d244d5842a19d433c81c91c4e0a3c70c852d2582190a13cc1ed042a072c7138dc5051e38641298e470a5a0f4c7158e2f1c421cbc17e8e2304f2142413f8305063a12946f342fd9c8e19ec33a83d9132a0c7429b85a484f3094c1e98e211c8e388c284809504f20bf41418de7060a129605b81250fa509e633d8675042e05e413c80a5023e16a2201c4450cde18da165c04f0121032633a86790a7218e2008c0c90f020042030d1ef16a100460308010819300440648061802e012c00386750cde0184165881102b60e0425486c4859719d433786c280c3005c0258007009a014433d866f059602cc04a815b0b06078c20180611c15075e40587110f2901860eb821300c2375a201cbe90b5a2f8a0bac80b0e2205d2165c0a50805032600880170096001c33a866f01920b2c25486c50807078c0fe42cb842647bc59441fd84261b2c5a841eb909a0f1a064c011002e012c003804d009e056c052814f06e20d9c1ba80c903fa06bc225844f110a21340f5843083fb06bc222844b0cde113c1e388b3086222240f5c4050e9a0a12064c011009a013c0288017035e1114225844f05060fb40648719078e10c42028877080607ac02f40c9803a007c222866f089e19e437c883f1166222441a40118022032405d81fd015e07b4055824f0596085c10a866f09aa00cc33a84a489ab19ec28e44b583be00020b0c215042e0582252c6c30d990b2e33d867506ee0dc425482cb237e14cc2d042cb888a19bc3ca87191165093e10a82170de21bcc019421f836239920fec07d019202ec008828483bf399c1478eb881930044124821f03fa00440d786750cf202bc05580c90296077c05a85390c762b9402f800905122a320efc67b042a19d410b825303bd087e0fe8011049202bc1e98253043d092633d8675237902d67e680b4843f14fc7e980b5816a39f20fec0110cf619d438e809104d60bd48de8006802304140fe815702b6001c04f807b00fa087c38e826d076a004210fc4450cde18dc10f4225912622ca10fcfcd012a39f472e81290a1206c2008c1fd02ae056c003807d00f6027c0a88105080e19bc33c871d096a09b430d801080c3086c5e44011800e01840d786750cf218ec02f824f072600446f98e9f1c12375405b865a802300441308e068023189c10981dd002213b45e941fd820a06bc33a866f0cf202cc05585030a8214dc030807700f618ec572861500be07ac38e809104d60bd40fe8ea31c1a004475841fd849e1cb414a8ded1b9e39e44858e0283d719e433786150cea06bc31d8097025200440d8ceb1051e38fa094ce3b051e3a8a04bce0d051e37fa048c2eb1389017e33c866f0c2a19d40d7863b1cca398c70080118c4e18040ee8c128017004475d80970a0604a4752800b1c9e0124387805f1b6e150429b8ec51d661cac14782a1054a39ac73f8e9102b6024471483b31366454c1e68e0f009a080c572409184023af44c7405f80be3acc034808d02523a940058e4f0092025c2818549012238a40f381b101360a3414f8e6b1cfe0fc40958df68363025c046805f025215247598ea50a06246448b9153238249c41fb890e8123025c046805f025215240058e4f051a0a8c73583f91d21017e0058e4f012e004475d853510c5002e0948ea5012e140c0088ebb0362005c01a8055009e016402f8db71c1e002c75985351d8a07cc4a28091135e247c14d809b1cd6018c1ec831d1bed02460d8804f1b6e005c02a805f1bb6048409185791bed002e0d8804f1b6e01a402c8e0f00aa376c01a80970a0607cc47f81b1012e013c27281290a923a9402c8e0f0c0236dc0f98069006a140c48c91530122002c76741b183d60c8404b850303623b140088ebb0a6a3acc2a08db700d207ac70781f302523a94300800b9106264c00541eb80223aec04b81b11d8a15046db85351d6604a475287170a0611142278ecf24e226948e083f71da607ac136888b078507ae04b80111d7614d475985411b6e140c0948ea51d9e49c44d291c107ee3b4c4d591730bfe19e433786130dc2135474881d5052e1964735862703d506c612881291d4a025c0088ebb042a19d43378679042e06c46db85371d66087c76786130bfe089426a80a103fa00cc7148fbf059508960088ebb012e06c46db821f02523a9429b8eb30e561c041288503042a111422782171c1e011c1e689a523820ecc714807900661b8c13683c3040210840e4421f812e004475d81b11b6e14dc75981291d4a1c0428184b51d220c8470784a5053218943138e6b1da607ae2708e2883631d3c0d88eb30982162c40641b1825202343a7809709ca1522094c09700223aec29d853d1d8a36dc0d88ddb025205641568e7e8363004475d80970a5e3acc29e8db700d214ec762872b0a06085433a866f0cf2085c0d88e4f2312017439181eb1c1e20341578081010a3a446fb8e290c761d6c313890b1d9e185c3018b3283d706c4727872300ba004475d80970a7a36dc29d8ec5055e09b41da8e908363004475d80970a7a36dc29d8862812f025c04a81b11bee020c03b81ea8363025404b81b11c5201e404381eb9b6e145475941b18206087c73581b11d4a025c00b80111d761144222844b03d636dc112824902ae056c73f833105fe0c1c0ed8fc118c909260d7821f1cd606c475280111d76084c225844f0252)) (q (ReplayFast.packedGroup 6 0x85c18e811e819302d4004867b0cea0324723812902f20254069813f0b3e04a40bc809501a604fc7458e471d263a3c393815b10220dfc1c08305063a0bc46f784a51ba104fe33a866f098214dc2c586c31d1a012c052813f1ba105e6747807b04a60f4c28f8e8881a701ec12983d31d1219d433780d309820bf429b858b0d863a3402680a70d6e38147ce91b481a705ec281844b088a12bc4078e470cf619d474580d3063a16a2069c2cb1c7201ec12983d31d1201247238e93042e0a0c08f837d02f237bc16382f1009a13ac6e88e05136602dc092821b114e034a0bdc07b088a2b0c0528179050504a6723867b0cea1c44405874107e21d842a085a4819302d416580090cf619d410b80111d1e03246f780770362047c19285bf1d1204a42a085390b3d04a60ba82611d15032600480b5059600447478e6108a20854109844b042e040c094807902f607441788dd1024a032419d8e93061a29745b08a5b043600cc0268e0481931c444a98541019107464058445089635641c0417b82b6040c33d86750b4a0326388867b0cea03244a94129801202d416580111d1e1c4433a866f0252056c0e8895302f6140c04f8371028d074608184cc82f705540ad871112a6492c29f91be82530024227844b07f6040c05a8213042e04a40928dd1009604c617880f6825302d400482cb00223a3c3888e610cf6114433a844b16ea09cc5b8833b12a61504064c5390b4102d60048451089602d403b807b0662032404e81291cea37bc7308131060e2dc2094c0b501920274004844f0896074403d83fb00ee005c22284ab02f6077c0208133026204a473d41df96ee103c5ba40c9816a01f403b867b0cea03242d4417b9bd60a446f640c982f6112c00484450956084c8f780b50ff20924064873b07d903260bd844b0012111425580b5042647bc12480b30bb60254082807d00f607440ef80c903c22fa45e4823b17bd092604f85d305cd077e7478e8b0a123a220bdc2490169058638e82f504d502d62258009088a12ac33a866f000e012c05a80af0156140c0ab81478d8609e438440b5800e012c0b0817902f6112c0048445095619ec10a8675042e077c0198253028e02d20efc0070896002422284ab0cf619d426081df14ae06c40ab85a083bf084c0ef41d1842a085c03c8007009605ec19480b504a613841e980330982100c15581d10252150a201c4c100f2085433a86790c72072a155c0a905550ca603c8007009619ec10a86750806072405780ab065215040d885a0880701e4003804b02c205e42258009088a12ac33d8675028f051c056876101b206c43fa85a484f3084c127cabd153208ec5694147842a19d433782170a8202a4361814715a22b4c019421f9c06180473b41ed842a085c5848b0b0065032670c8291051638741658e16812f392c1458e688023004415282991c61004671c828f1cc1002633a867900220804064800904a614b41e9863d012e07b44ca82aa83db094c10a8213042e02a405381790066287c2118a5703bf2af411b8a98828f084c7c182e6825315ec8f540978e82109c50f40098022080433a86790012025c4c582ce812f032400484c1028e00441018451089619bc33c80b5012e185409481ed03be14dc06c8591012a163c28f833b1d8e39a47068dd91bea0c3430081251735077e0a382150cea19bc10b86c303be0254053803315a21adc25a41ed8152056c04a81df8a32147c75c40978192004410082030cea19bc33c871b00a214cc32081790c2e1404442863c8013032410a8217001206c42018097020a462442e80b4812f032400880090362100c0e880a702c2093c2818217023e080c0ea84510426112c2a185950b9617542e983330f2a0b2c1b282e71f0604a404b821e825304a47314097812e39a47218e00812f025c03a866683a302b404a8051036906c60a5814f000d002606480110cf619d400485a10e2211442258541101203643b080070e7610bc0ad833b06fd002606480110402080c0ea80090a06029c1428105036202440bd8006836319ec33a866f0cf206c470b8e4b176637fc718816b0c4e1cb44b541b18cf219bc30a86750c7606c47348e191cca380439581d0836306c404b828f0252389c30086271991002600882010cea19e431d80c9042a085c0f68095036a04148c48009036214340ef40c98022028404a807700fa0324392828483db39a473285130129032633a867b04f1004633d8675002207b4064807700f601f403c8e191c3a0a5426a40c983da004410a8007009602bc055817902ae05ec28e853f15ca14f40e581c907de032229ec6790cde185433a86c31c4a38846fe86b72369147605a86091c2e38741508e2682f70bd40bd41ed8022085416581ed1c2e01e40e581c907de100c725851d000214f429286fc8a7b19d433c86388a3b19d433c815b016614dc31c41ed83da004433d867500ee01ec03e80791c320a3c26ace2704f3143c2d441ed802219d433c840304f2135428e83ef03da18e21f5c67b0cea053c2d041ed8022100c13c84d50a3a0fac1f781ed059614f42bc80b3015e02540ad805103be14640944579851e376433d86750cde14dc29985830d86077c09485670d6e331a29ec6791cd248bc059809502b6149473344ed8cf619d4276451d8cea19e4713828f1c3214b431e44ed8166) (q (ReplayFast.packedGroup 6 0x5e41fd820b05160f3c04880d31d9a18543008bfa807736946d181dd1b5219d4225844f0cf2222c31e84051b7a0f6c314820717f900d600480b51b4a36a440584510cea112c2278679021e05e4445863d080a36f439b83db0c52356c01a81ed0a1e36e44678d5d0f32345c08e833a806b00244458dbd006a016c6d7803b026502d60048da9016a041c0bc810f80b20242083c009042a222c37081ff1b7a369c39b81070796043c6d78ae50076012400b81cb0c3e04ce44888611b75043e10a821300b610840d141078cea19e48b481cd010e18e205ac009088a19bc05a80d30c6e05e2069c05d012102d60048da31b5e00ec05a889102f2024400b88831b5a36a410a844b089e0ff46de81d307a21cdc30f8b06816b00ec0048da30c02011c6dd870b24ae26ac511808f111636f44138838811f0024222844f02f20f0c17587d080770024281850702ea36c2008c00b00120854008803b04b21c7404882eb00b201543c38017006a01741348393011e02d47668db51b4636ec380851f079a18044d5915522e6288c95192b71b4a209c6de83ef0392074c0ea895c816b02d47068dd91d923a8c0f986010e1618741d840b5853614ac6e68e011cde398c93881f303bd023e005803b0e3a0bac134839300221e1c048805d00b2186401a801700aa096400486750cf202d4052852d0c7a023c08380d31bea37946fd8df10a56043c93841079c4e38846fe8e2f020e38b2069c0d30c523b2c7558e150e020ec4087d1572545034e565810f1c2a034c6f0410f8c32043c7098e070bfe3322087c0d31bb2377c6e981078a5649c441381b081a7079c0318123016e196c7518ea90a5649fc8ce809a811f19d433c863d006a3b346d18d9f1b4a36846de84b9254618040b580b700d618a449b8b330f8d00ee0088009025200ec6da808f016a36942968dbd0c5219d433c863d04a6085410b81e317ce2b3c1038033084e016c8b692c113ee0252047c011001204a401d8db51b4e1c0c04780d3014a022426789090509034e00480b501a6022420e8db081a7002405a8da50cea19e42968dbd0c7a18a45bf40a58fd2020409a408f801204840478da10102034a047c121001202d46d28213011e0bc409880fd00a6015c0e8857b1b4636bc6df8db30a52077435a85f2811f04946cf403b8022002409480b5026602940478017010205ec01d8121024604c46ec403b8022002409480b50266029404780891d62189c28a8e4b0076079c03283e4811f00440048129016a04cc0528e4b0076079c03286750cf214b4765863d020e023c48b809b0a0614544ca8eb0811f18a40f3806523824aa404783f71d6217f49608305063a0f2c0bd86310371041e0088009025202d409980a504260484069817b024604bc6ec8eb905e215ec07e40b5842a19d433c808509c22a3a052c2a7001204a400880a5016a37fc0f9852b0cf619d433c81af020e005c02b852d1362372431e85e5021e38fc2fe8995063a14bc2d2410f821e091c0008de9026b054c069410780ca0a9c00481290022029405a8dff03e600e425f852b04a619ec10a86750cde19e410b858b00662ecc040872b02f60ecc4dd891f0136048409181311b9102d638d84bf0a56094c33d82150cea19bc33c821700b6162c0198bb3010a1cac70b81e70c4e0ecc4db9173230e2ec427185770a950296153852b025219d433c8e3b014a37fc4f084c1011217f496085a70b1614b418e863d1c2e014c72b817b132a18a46e4854d0bae048c4a840a58a560a9c33d86750cde19e40f989450c0226944d591c122e6029472b852d18020224040831f176605ec27585e4814b14ac1fb8e3f0cb2169c3148e168023002405a80a50022051a052cdad014a36d205ac009016a096438e809105d6016402a8017006a017413489b1072604fc4088135020e3b346d68da31b3e36d40fa894503bf180430e4107801202d40ef81e100c607f47478dd91d4614840fd80b70246026c08389171d624aa44f385fc83fb018c29582af1c0a374474481f3128a048c533413f816a005c4d8813e816b02d46da8da9053236b20f0ce93055e3b1a0efcdf5055e37ba0bcc1791b4e36a41458dac83a3203c2f141318426085c098413f8cea19ec3f485a4825304fc0948db483632a2495b417b9bea0a9c6f441339c4e0a9c70b40b5816a04ca0bcc17905460a5c71841799cc20a3471c41479d1e0a9c71c4011855e004209fc13f1cd20a34725413f85360a9c71841339d1e0a6c73041298aa636a205ac2af052e39a2052c2a5055e369a008cdb50546392a004c0b5001200440528095012e094c03d83d31c8e06d426083d925820bf42c5831d009a13b4064c1c50411025e405874107d900460528095019202d416580090022025c0ba81291cca14342838e67020a398a094c675016a0b2c06480090022025c0528175012a19ec337867905162ecc28685070002041471d40a5819202d41658009042a19d43378217014a004404b85410a721b0c1f581330516000435b81f915a207f405080a710ba00cc0948de8826719bc33a86c31cce1adc0fc8e67042a085c56881fd0142029c42e80331bd604a60998a72814b032433a866f0252130429b858b0d86029405381f903f904a605a8e4700f6140c09f81290cea19bc0ad8146827f002405a8e4700f605ec094cb2b01a7) (ReplayFast.packedGroup 6 0x11c1e64309897a153a112c47f0449077623681dc83b31abc0ec41d18d160742085c07d02150c1e2338c7e85fb148493842f388de20b2173c69512bd0b2e3e6873106161d943cf42ab88ca08aa09ac71d026904361d7810c820f1c7c08342798982162a0edc05d03b509be34d8f7884d314fc4cb408981122652130c05d0f3909361098473116e1e3c3bf867d0bea1be2124c0c506560be2123d1ab1f4203ea112c6a31239087e43588750ef507f626d8699086907ee6a98582832f03b40cb41f5a236230445e866307ae024a0f6c3710961078623d8799069a27ba0efc84f1681077642688b083b31eec43688c683a315442e68586836321bc44c417b90de231a0b7c699235505863c991a882a71ed437c41478b9e492209fc86d107504d602a82f504dd04ce2b9857d0cf904c630183a1030d04b6029822325020eaa086c16f07c5042e29b80d8820f016c08640d3859e1aac29c87150c82265c34885ef257502f6024870f09a102d638a853105e602249368991014b1a442a8879a812f1d044e185e10ec1024603d874b0659017e2e5921c808314ec4b4403b84762f22008c6750896113c33c8835114a232a005c52f12d10026005801100760024288805f00c6001c044803b0012017c03180070a220204020405f80be255473e405f855a3aba020c0090cf619d402085a8801300ec00483091b5636d4031875280831d9c01d844f0cf214443a3805f0c120104156829f1d6237d47138e4b097601a4096871d00c6001c6ec8027002e00dc05b91d904da09ac1da83b7058e383441a81d902d630041828109125e48d44538901136a246c7f686d70a36026c2ad8ea30a060312020c03b00be1f5c70e8e791cfa24a4153872b1c6a231438e80631376001c0208dcf123e005c01b809b06f20764701405f80be0abc1568e7480bf2b7c73e403b888a19bc39480910076018c00380170e2209b4004830900be3a1415482931d2e39c4287874108420292048c0090076018c1848007010a02442878007010e19ec33a807f0b51017e004803b00c60c24003805f1c3a371415482931c3e38642878089010238ac7118de70a2a1f7202fc05f089e112c3a084050cea1cec467803b0e22018c003801704da0024184874101220edc370873b0fb2114422583330e7e19bc33c8757112610ac30b8bb10fca27fc45d84ee80bf00ec0318007002e060c388826d004e002418482510cea112c337844f0cf218f404b88930dc2143c1db88cb0c2e20d437c877d0f060fb40f28421085a02943ec87e5117602d4041805f05260f6c73c862b1ab902d600384f501150296228844b01020cdc14040978e2200ec0318007002e09b4013800906120944228844b089e19e41ff809101020a0419b87670df2210c41a409181220fd472e409185260a5c73a408f89ea1512031c05502c100ee00480350e8200ec6d58da7053a36b41fc8009053a36b44498dbf1b4a19d4225866f0cf22244445863d1b7636f4465862900c620243fa8db30d8236e435a88bb1b39018e0048629053a36b44498dbf0cea19bc1f68063011e36ca031c5030a6a14ec6d88daf00e6197c02492888077002401a87410cf619d43378679007638d459383f91c2e01944498891111618f47298e5703ce18a403183ed0a06024429a853b17661f8471d40919cb619d43378001011f1b043f586b51b35018e72d86750cde20243af80010d82149c35a8d8680770a8c14f8e75011e018c449803a80c711442258c01157e14b201dc44b0cea023c4668e871d020fe470e824d0e82094c388844f0cf23a1401d88910e5e22ec73c86431d0620d425d862b104e1c34031408f8e82094c38387d480c7488c5a387630df100ee743844b0cea224474283f91c3a1d04228866f0cf2139426080890bfa162c18c8007066e18f48b7805700a6459410f86290d6a1b043098d94806b3f3c72e8fe31c6900460058009002200d401d8179112200d401d800902f2224c3378445116500ee01a84450cde024402c803b044a023a01dc71105d6213413440358cf619d40528097017a00d40988062806b02f4083803510ae222c441803b01220bac00b8a6a80c7041c05e8eb50012025c05a867b014a19bc33a86791bf2140c01a80d3103a394403182a303ce042c74940bd8e8226c418f8027010a106c140406380c6377476c8123017a49aa069c7110e82025c28180a50cf619d4337867901220bac02c80d3002e09a49348a1f084237e475a8ed91c223a9c749806303f62002083c6750f2e025c052867b020e04c629a85a4820f029408340b58426085c17880b502b2151402b857f01fd041e33d86750f2e16a205ac21305e204c407e80570af6151201dce511db20a8c4458e92806b1c44004844f0cf200d412980a5012e1d046d085030076222c1fc8891112636f46d288351b7e01ac05a83cb2582287c1408db1004e143c18287350cbe1be46dc89b50ec622ec50687a2816b002401d888b1b7a00d44488dbb104e19d44498dbf07f2369433c863d012e140c05280b50112143c6d88db91176219201dc035012e002405286790076369404284e1245e02d693485890cf619d48c685a4807700d43a080a50cf619d401d92c105020c7c2d4403b835e1114225866f089e1ca41ff40358012112c337844f0cf236a405a8da5006a368c0ee803b1b5a)))) (q (q (ReplayFast.packedGroup 6 0x21634288aa80a7119c66b867f0eda217449386e1178a249c642834f0f32119c3b68ca5024210bc19484b3088e18a464a827308160e14029808505e203e409b8125062625ec4928989056a28cc3a78857113903e67a98acd1ead02168688acd20e5014e2178329088e12cc314844908ce1f4c49381610eda1dc466188b10cd619a43368053010a41d43ef87db01f1021613f83d9010a081207cd06f20e217ac2a0820e80a70c84180814900a603e242ec67f0eb619fc217812106fa12ca394c211186519fe66b84670242217433f89270d9609bc63d8319147a0ee417a84b1190a120c1a787d31122210c011827f0be618c233fc72919ae217420386cb04de31ec7688a3d077220dc3b88177018e31cc64a825b0cfd217623384b3095e120c2428c850d9632941378c7b06323b4451e88370ee231cc0bb80c710ba213464a485d870a116c601897117d224b442e492f8d26184a494cc7b1da228f43b881771cb119fe22d867e9243305c16c48658d32064c4324237996608dc619491d934208921cbcacd20e901de0e180770419024e1088093072e088248dc29b20d5243e7d98acd1f59242e4bf83a28fb320343ec8bd4901b05f4406490984b6343a482ce33095d24063908933116123d643b81ca91cf1e64422c2b91089231623387d290eb11541d3486581e608a2431c8690bea18e2417c749105d218615c845b10551d4e35587530761217620683a690873b447d081a882c311c40b047f788e21fda41dc47108a520ce46e87d2906311f4482443d870a10f2416c8330bee0e4240ec17707450e961c283a4837719a40dd40f9805203e2406c17f18bd200643b889c8fa71a4c6e341b383661f4a1ffc38d07fd1fd6425911c8fd71e3c09f443d991a10f23c7c6970f1d1fa642588988fcb1dc43f647e18ee220dc45b47dd91be147421f84ce8f1f1e3c42488ae83d31a5c8d488b30efe1e3c0f447018d2e1e242a887008737212c457439787360e5c49a82d48127116c04947d982fa060460a46e18dc2346423f8d2e87330e6416a47d7891621c44728f748127251c4a6809312e61f5621d839505a91f4e23f885923ee08923e6c27706611e9e1c684528873015418bc71704d90c4e18b843906251e9643b81c5254e17f431f47a3854e433a3d0c94b125a0e8a3cec79d1a66104c6a7479d8816103c69c4787881641d23c1c2ff05f60154038477d870e21343a5477b88da2ed21dfc05500a60efa3b1c46d085635623adc48506511d5e22b82d687a71edc1e947538b5213c42f5474b88da1c1c45b4747878601641e047418042005c07d47378e0e22c239ac6ab22611cbe14c8f068b1713c4355858a87af0f5c67a835b1aed1cb60d98cd08ceb1d5433a472b8f721efc37c472986a60d84687465f8cbe0cda0f8c69708da21340f847278d2e1e240a343b9877209ba392c84d11ba09ba391c5f70cf91c3e2d285a30aae28d20d0c84f0d2a0682384c48b11e906860d0911c8e0f0f0438e844a83eb12044bb81f48d6b121c35a470385720b52380d2490b02015c90846fd8ebe227a370c47d0902357a36bc2a520c91b362ea85368d873bec77382a51e051ad647384ce87730ee476846758e96225a333c5b7069e12043cc86608c571ed4315466386ba0d846bb46318c62400c4fc8f108c6318c414d82a71fc9197e3df8a1f0661196e0e089f08187213406146379e2a41ac146900a8c633ba41478ef88c571eec423462988d221340ee82eb0781189607091788c3b13cc2d1461b8eaa2272308c5f510d2210c22746099e0e3c5414a8f2e8c030e1c1fd45f3815617cc02682268be7012c05545f180f207222c4c5891e0d100e35584028247048c7ac41538d5e07640a988cc8bcb41d478382a31ff1178e24384ae8b772b3472288c88b6301ec50f45a78bfe430a2d0c6a3065d167e3518cd08b2b1a64924458b93c618ea0b9ce4502e609fc042863e8b133bdc1478f2e8afb19d44654579909a3dba276c5b109d915de23688eb0a3915ce22c84571885154e3c588eb03b9153e3558088833b213c0ce83c48247048c78e453d91ba458a29bc75f0a9514be16191d48807100c31d452d89e21512294d1310359133e3d784ce8a3b1e248d4451b89e2168a288c1c309f218fa0c4c4c90ad906160c480050309143e8b18d1089eb103c58644ef857e114a276c4c9128615b20fac1f50621135603b80ac899f1abc46644cd8bde48a225ec11d12c512ee10a83892259098e1318199078912e64b9894c896b481400b9200894b1b94371844d08860b041e183c100b20634019444f871620d2225c3c107860164135443595d62bb437c441d96922d2c37c441b90de2752201c6770b3d0fde19983f7066d0fe689c861108a5060e02a818287ef020450f43f5a356445c029920087df12fc260854287d7273c50943e5857e1be21f1c05709c50f6603d827e87af0d8c1ab8d0e87a71ef437c43d18be2184a1e7c8e322c50b9e23582e6879b067430c43b790d60eaa1dac86b10ea1be21d9c7a50f561be21d8c6ab0b490ebe278863e87571e9c3d686f886f3120441840998b7602620f0c8d503c104c60228130812f150404b41fd8e3e07f2197c481178107ee2a881fa816b09e405a432b8bee1e82194c4671b110c7e2f78f30863b090c7cf431988e22942039c715065d00560398014808f) (q (ReplayFast.packedGroup 6 0x20e436c87770ab616cc2b58a0d1eb205642f549ff84b6293a4f5c9ff11b207744f58d3e949f40642ff900c93ff07741cd81370f1e34f46728d3b0ee627fa51fc2cf2191242651b87150e221d6438b875d1116220c44389088b4f169c86c490998f607741cd813711621e3c457868d121235dc6b3864f1ae124264848c571a82361467e8d7f0826060412d80d11f3604b47a149099212104c5288d4c9213293c51f890914a3193c6a54a4fa032407480685ff0d72365a484c9091a9928fe12d89090c9e342a51bc7111106221c4fb4a35a0fe141c83c4a339e2e141c78c4a1d9dfe141c77e4a159dda141c7774a13847230d24ffc9ff221d134e8c084d2941b0004883839d2199282e0ad84b29413478404443d58bfe0f524ffc5ff21d527e681d8507205927de23388b083670e140d949f18ba621f24f6c387083e28724f3c8ef1985256e426895a93c30d6424e41cd91ba07324eac46711e614724e7c4090939231647788c4939b1234464437f86fe272612d8000938f1e244e2c8eb0735258645082b923f20cba28bc9610b45142e28585230a2e426209bc471026d14be3dc852e88a311440048771088a0bfa126c69b049926c623f8d1493432a6411a8a7e932f30dc11a8bec932b21dc31c499397ba08d46134991848229f22c0c5510b01263e6138225186d263664d8225196d24a64948aba833b10b40ce498b8c96193c59a40bf831a02fa4c2cf0f051a418a4bdcabd04762a624b7c6a10d3e33524b5c71f09c525a63508b8492c71aac31d47df8ce21f7a4b0c3b10a010f8e2bf83e292bf138431c450ba13a142c85245099e223c2c2848f0c92bb19dc336861692b711b445b4959888e10fc1e049558052006c07d495185120a7c780435d84a20d72473c69b116d0bd617a8f7286bb095417d411f91ce0d7408f46358ee2002205fc5f7017d136e06284db0c6a1c7c1e249458d360fd249ac6b10d962d4411a8b5c908f11b442388b68b031a5c2c049338f0a1e2427143c7888e0f1a066c0cd18410e260748032817f0e2405f43eb87d6170a08fcb6f06a2239a00cc019002e047a494c23b152d243e05180ff02c51b0e656823b185900ee01d8bdf046a30a201dc24100750f8e38d83e28c5f18bc14c890f051e0a9c36142998c5e0abc14c86c2921f3bac14d8fe68c5f18bc487828b05461b0a487d071051a3c6a317d0131fde0a5c779431d8d620c745e68b65046a2d52116c0830e92001c280862f0459180603f80810c011f667c18b7704762d72370c7d90dc233741a98b968fb30d743ec416f81da05ba473cc6b06a62dda1efc47707bd22ae23e8a328fd71ac411e8b5104822dda282c3470a091f7e33b85a88fb30d1c1a88b868dc30d2419f8b8885e71a5417946498046005c0d544378aa203bc2e8918e880b300c4b7832e87db1a4c35791a7115e22d4354843f0f7623321cdc693073507360ec86af039a1dfc8d3425fa02e22ec80d41ed88f633620e6c1e90fd610fc4654071992a097c35791af0f6a1eec24388cb00e2084c2329139080901c612f848700e207b40e643138ee624ea0e6c25f22c61abc8d78487086e16ec66b879706720ca40e683130e5230cc6398c85194a11741aa847d04e6386c1f641ed88c607b2294c33f0a5110de7bb825f992a336421b846500a6097c3ec8b8084bf192466b843708ca1f7c2b7892b0dc231cc1aa825e90bb09bc51f8c7a8cc71c643ca425f98e632146528cc704b6116c33182b90ee6097a3efc64919ae10dc02987df1751211623f835508b6228447347df80a62e4c1aa89288c93192421b47d981d60dc4113915f08920be4396c2ff00b229ea21bc4371929198e1aa8799193914a615c8310886f336421b8a2d0a52118c66b8437139a198c4938c850f320d2c13987d3034e1f644874663939a3292294c437145a335c21b846712021f4c0d387d918e6096c1aa8f98886f01c44e6833d06e20dac66b86e119b230cc642845d11421ca43cc83ed98e62114652437f83b624cc190d21f031d097e67c82d684bb19bc71e8008824b3fec3f38fae813313ec32140719702014e2948053024a3d3c11e40538a52014c21b848b0f3a0484246837f087e198c09281d9050208f466b8c9504de31ec768832100e22244101863080e3417c7fd8071051a097c12e90911e120fb429f85390a82422c8468099211d1a161c28860886f049423984368cff096c69c443780a6049410991390d5e233421b88ca8ccf487c3f382268c53305c1d145e38e221c6444b452980a6121c0928465042644e435788cb235e10de3da87bb080b084c202431386263292202c69b0a51100626f8618863f1a5418f43d788ca178a189c72d17d10ad60788193044d048e0918f8a824b08dc0928053090e118c257842f0d9501c6147829b1ff63c24027807104da1c7445841cb84ae00bc01281cb080909f61c88452826f1e44095c8491161049642e823681f3096c1d4405399b204dc09280f908e609bc63d8fa11da228f411587710316031c0298161063203848f98cd706c623548508ad115a6332c663803309921a0c04a86670142321478a84bd02563e22029c0f9147a031c0928ed102ee31ec3b8826f106e3d3c09b805307ae335c46a8c73192a104c21b420590e618fa0a4c27d0801021622e8084826f014c659412580a608f207cc053046d) (ReplayFast.packedGroup 6 0x1ce40028fdb13460754059400582420034443888b00063c7403c85be80070034443888b0e7a00547ed81e700ca000c7ac8037000a026c09d8139219a01cc84b4005910e222c00a8fdb0016432431380651ae5000e443888b002a3f6c00590c90c4e01940f3800d007201647c584e9136a26dc4dd92352462247c04d8003000a04240dc8049060a0f2c722907480b3221c445800d1d361cf4024907507e202041969097053e4072024c28d203a0a4c01e90968073221c445800d0c460514866400b910e222c00a8fdb03ce02340068e9b025a220c39e8531009249b42cb800b001e188c866812f1f16020c0528500801f02347ac812302761644866400b910e222c0068883011a00547ed81e70a62012405a90750b2e156c032812d0e7a00e4866800f001616447ac90d51f1600dc05b809b1232229c06b82d305a2407438990968073221c39e8883111604b400680150a6202347ed81e70092165c2d580390ab649b474d80590afe15d486a860f0c66140404185991f16435c39987cb0eca0c341f5879e80b300340968531110e220c445808d002a3f6c0f3804924da1cf42cb80390c161a440328e9b1eb2492401b8133013618cc48b85012552020c2cc8f8b0496435a01cc08d1fb6079c024926d0d2243640238065097e3a6c1058fb7127a257488e8a8716ae00e40b586710a02026c417808312320b8c49c8767030e04c421b839304c24072024d0d900b601741e2820b1f6e40741d08bf6808f17ec301926d00b63eda00ac00d1116221c00a90c90a62067a00ac00d1116220c44390d9025a138483a80150bf6180c7db805b09c649b42ad853b219a051435b8bae802b221c44584e120ea00544f489d6802b221c44584e120ea00344458887017201a400a403d85d2076a00ac1f70cba1adc86686231eb200dc47f400d9116221c00a8f1d001a425c0a188871116003484b90c31106436400a8f1d05fa26bc48f803d06060a4c83a804700ca018a023c2c701350036443888b2186220c86c80151e3a0bf44d7891f007a0c0c02490cd001a3f6c0f38065013604bc09d8f8b1eb20fc483a828d203a0ba40c1400d910e222c02490cd2186220c86c80151e3a0bf44d7891f134a470401e8303025a1cf442b81af008e15143af84e50982021c270907500ce003486b859d1f1604bc04d828d03e640747db825100b205b4135803305d20b84636400d80ce433486190d905fa26bc48f89ab144645cc8aa89a5007a1c2c2d38e9d1d363a643cb828d203a09440c78393107a1b6441288290df200347db810f00b20eec1d691d504d61124277400d83e649fc0c281870cba026c340800d0d3e16d418486dd0c59063e86685a721860c5c3e8843900b20bac7ac818f0c3243542b387cb1b1d011e0cf804721910126096873d102e1d84443888b2186220c86c80151e3a0bf44d59173134a470418185a70a6a432402481410cb241d4163c1e700c713847ed40499e3a0bf44d291c10c4e3f6c023c4e10db641d200ac303110e220c44585a721864364096873d002a425c02384dd2199011e38580630c3e0b3c86486271fb6138483a82c71366454c2659257008e15940248fb721aa043c80e42c7859e1b6c864406380c61adc32b40638e1627648a984cb24ae15942b3804921aa3d64031901c802b222c44382cb219a1adc00a41418e72477200ac8871106222c2d390d921861c2c18182cb219a00547ac8567099626a448181410b810056443888b0596433418188832186012c00a90d521b2018c80e8049051241d42708fdb0d6e078c1ea4015910e222c16590cd0606220c86c90c30e16169c3f18565099626a44d58a0114460b1c3ba86d9107a0e4c00a83172039005644388831116169c86c90c30e160c0c16590cd0aca132c4d48a010fc60b1c3ba86d3134a470439e828920ea13842d88fdb10ee005451f42c7858e0b341de901c85970c0c4458883110e4364861870b025a1cf42a0876110121ffc86a90d706163d640ab82ca861715ac0218a07129d0b2e025810b09aa43247c584eb127e0b2a181c88b110e430c096873d0a06148428c85071e3a433486482cf10ee163c86b85911f160c0c84b830b0ec2042c2d885dd1012173c7ac833521aa15ac0938b988a1f432428390c289a3431428390bc8737439428390ee82d342ec2908f18825b04b44848a370e2a1c443ac87171116220c4438c7b03ba0e6c09b878f115e1a34268835f0a1e19fc3278169082627fa0b4cc471a8a03442d784c90ee63d7c8718169213d19fe1af867f188a350c6a480d10b5e1dcc46c8f6d220a05a4859467f8826096c80a901d0ee623646c6450f8a1e30fc11d8d088a1f143c3278d028a1f0d7c28784130c9e33aa287c4c92186422c32788d50a1e0dea268c4d119e6193c67a44d189a234dc6b78d6b04b61dcc35c905689a313443b9867e89a31344264867f8c9e35b2268d0250c9e19fa096c909146e1c4438b875d1106221c2688c7b03ba0e6c09b88b10f1e313469a8d6319e235840c0825b01a21dcc7d2812d1e991346443888311161d7438b87590e221c5448489eb0df6104c2688777149e096c09b88af0d1a33ea3bbc8871106222c37d875d0e2e1d643888715121227ac268839b115e1a346c144d188260d7c35888d921b2430c86a901d212e169c024825b09a226a44d58a011446))) (q (ReplayFast.packedGroup 6 0x131449741338dc61bac28184c10266141c28f87611e5104ce25f84c10a061bac3718f1f0a261d84791412f93162d0c3238b38824f130426283e881671ab4059410f897e2c6c542864b0c9e2c5c58a831f12f5042608785070a2a12fc0488daf0211048e78f851f1e51043e04885d9012213040878db10211043e25f84c10a061bac371852b0a421d8486e4109817228a2082c4c1097e1d7c054854881af1d7c2a140d3898213144ca40b98986131435e86bf0cf9024604884c1097e02e478f850d1e4102e628c85071e4d02462908090816b204c3b040b38982131409e409b8152151204bc4610961024626084bf0a4e145486d408d8dbe1b9c3ca408788ca2842040c50b0a1101ee42a89ec80e70a8403940798b5a1b0a039c069054a423a034d0cb053a42a2033c34b142d01963af83ee80c71b2c49a8b8080b31fac11e8b80809f2f3418e8b5b175a08cc5b5404d8fb208dc5c0404980762fa4023ccb3008308cc619403d90e618e201cc8d713a500662328226801f1cec3fe8760800f118c1b984b0800b01e40268a208007140c09688830e7a221c3b08005003e005c00e800700b601440018a090506287c00783b510121ffc16182c90ede25743064003910e000c002800700a2222c02e800c801f003c28a852721dd003e796850d1e5500362f282970071001e002801d003e04b439e85030ec2000c4438007007a013c00582cf141221a431983b30e1e1be4006814f101614bc00c400d801a1464024400da1560a74000400b801a43bc28c90de800f0014096873d0a061d840018887102e001c027800b141227e414e801480170014003804b025a1cf42818761102e2024027821d003a007c0018887001e002c4fc4015a14e141c850400f825a1cf43b087ff102e2024001888b110e0b3c2c88869066a17742c686f90ede112422184ad0dc241ac145900a800f04b439e85030ec2205c0018887000e0102002c12d0e7a140c3b08887000a005401e88171106000c00780418082011c5048521009341e414890a0808f148486f4041825a1cf43b088170006221c7958f1505222824783403d807a3c9428c8f2c807b149c29090e4802b140c09688870e7a220c0018005001e0054293803d025a137c39e87610006221c2e782a9215500f639e8003110e01cc87780b5052e420200ac12d24da137c348873d0006221c79580b51e0e00540398175249200f401cc28b1ded005644380b51e0e000c1488f14801f140c3b087c5000e12fc93684df0bf6156c28685151e6e3cb4311804100e61ffc76f8f331e2a3cd416887050eca1dd45018a23053a3bdc128831704d60e4c234883d05fe20941f240078a0e14547924005825a1cf40018887000a001c00684dd0a0e3ab4850829d052240b41229078801b1394286839a80170a2c51a4007800a04b439e85030ec2000c4458883110e001c00584c100fa0b3c0cf859b021602bc434887710de18cc0aa8a93041212cc00683b3002a09bc494400d82aa12cc2d8814b103e3e4c28b83350e1e19ec060848f2272088c17b890e8017140c86f85190736137406c90a700f60a4483f4007800a04b439e85030ec2220c443800721be43e47b1870b0a3217fc021839b09ba20243ff90a721ea43dc4a7856b09a62812003c59b025a1cf4281876100fa1774167886f10ee21a4260888b1106221c0058007001a04642ce84b3091e207c0078852802b13d458c400f845a22b489c400d80161cf428187610bba058a005c73d0a061d842ee817512a6053c0dd88ae800b04b439e85030ec2000c443926d09be1a44002800d0016178401c83bd002a4924405829d001d00e63c68436801704b426f926d0e7a1d8400188870b36270c059907f00160ef414580148017000c44386910e7a1e341458291002a429c18b80730015003628180050019003e8538e8701a50036311812d09be12fc39e87610006221c007815501de00341de8015053a00de145906a802b396c069903a801f166c4e1907f05160a4481d803d214d0016281812d0e7a1d840018887000a188c2868ec3001e0004048803d006e4202007c62300290036129807b0b621b3c435821f0756207a002c5030a1a0014443812d1d861cf43b08003002a00040489081001a003c01bc29121550056145829d210242ac03d89c306de1b3a007c4e5029e348a006c12d09be49b4348873d0ec2000c44380b305220a2c855800110160c5c005c5870cee077a002c12d09be1cf42e78760800704b444588830e7a221c74d800d0006140c3b0800509be002c78e80d32192143486684dd020a188c04b87ff0bc2425c86a8f5920ea435c26a8f8b024e2602005c73d0a4e145486690c900e602d484b829320e9001628190d900b6017402b80511f6e0f1480e8f1d03e60e842938515219a43240cf800f0bba082c5a94003801a222c441888721b204b439e80031e3a14fc023800500163f6c03c82690ab614fc02887610b7e02bc3e285e103aa433435b865d0b92240c4ed400b800a221c445800d1d36000c78e80d3219204b444190d90a7e011c134855b00a212fc39e86270ec21f14005807b20ea1ce40a089a3136a075448180b30bc2170c866400b815e07544d187390e6241d486b82530b620edc3674005910e222c0068e9b00063c7406990c9025a220c86c853f008e014409089c320ea) (q (ReplayFast.packedGroup 6 0x15142a18227045b02a410484651586224c495422780862b4c03981b90eb62af2111c5cb158d087e232821b91de272a105c04315a6002c10581de816b02d453a85b51661002e0058094841712fc26085d70a8a02a4084c0430211077e0ef8a9883e7010c0598ad2816b16cc05a40b3816607cc104ca7f04822af20f9c0b30062239424387d703e61bc437a802d22c62684109846522be12bc1b8842b058a09f20f9c0b3037329fc11f8a568167036403980b303722af206cc00b012a130425f80d88373121c0dc41e7890e0ca2059c8b90d62093c472842f0166077e11c8a56839f23747bb41b991ca1582039c24314ad01a60398068836f417485b8289211102464798c7b0f16275434d8473005a091c0058ac5098212fc04841b5909a23bc137419f909e0f32099c16f147204ca0c7c26f101e22da0c3c78b1ed506163c48f6a82d31a6c2398c7b0a3a05a20c1c4710f1622c20bac25b06a23fea0b4c78b048d055e3ca89e682a300c400f84bf098a06ac425892e828b23cc0a1c78b19850506426844a82671e5463d412f8d323922093c84d024711b41e1410fa00e3fd41498ef481b302a42eb854481af02a410740d384261a6c89840b9a1ca15ac7b440b789060fea05ac5bd14d102ce54c83d715b500e635080388123179c06b40438016010c04a406f8d1e314a035c68b0b9a21f2021c68d13e1002e013801f0a060244057806b001601bc04886eb0dc6010c26e8a6c8087002c03580430a26141c03780910dc6130400f84bf036a02e405a815b02a2055c505909d1f1e3d74100820308523f7c7dd826d1082408a035c0d3001601bc0488503004e007c03588f9016610bc50580ac8167009c00f80ae80d71304262896300de007c04885030166002c01381270d5621dc05686f10dd6130401880270986056c0a885a903921f0c21784851586110c32f400b8016130426184bf098a01ac34686a7016e2c5c31c86c511a2000c0da867c816f002c32380b680d7002c06c8b1a808701ac02140b58122140c013801f0159010e03780910a061304013801f097e06d402180b50159036632780b782722c5205ac4bf0982437437586e3004e007c0ad9099016a407c0e7829520ed02d625f84c105424262021c4c10a3e12fc0da806f0122140c37586e3004e007c02190c7015a056c852829d052240c40e7907c8087147c03780910a061304013801f015a056c85284c102a2055c021406f898201ac09985070a3e1464876406b8016024428186eb0dc6009c00f80ad015e1d840ea8a93021e00fe1bb8a2e802b0ddc259400b801603642868015007e04cc25f84c10a06224c268806b092a426a01fc0910a06009c00f80ad01b2144c00a800b0122140c37586e3097e056c01f80b5092a427201fc00b0a061bac371803f016a048a01fc01f004e024428180af03aa055c0a8815b0242036428980150dc612fc0c28287056642747c78f5d1fbe3eec03780b70c4e05ac10d8841007e06dc811894104d6229c4b340d9802a024428186e30982009c00f84bf025e02b405780d902b605440a08f5b21323e3485d828705663f747dc8841203e10b41364141898212fc0ad8495213104be25f80150982140c005813300d6426444984952175005600a85190a3e141c00580910a06130425f806b036a43b405c815b103217ac09c86970e6a04ba035c6eb0dc6283a00ac0910a06009c00f80ad0016141c28f85190a061bac37184c1002a01ac24a80b5214901ae24a90a2802b146428f85070016130400a90ed1126431200ac0150a3e141c260908d030a429200ac09102ae054428f85070016140c2608015030a010e7c884c11ec202dc02186e3096e009c00f80af050e0acc7f08fbd12ca01ac0b5821b108224dc81887c704da2b0452540158a3e141c28186eb0dc6130405a90c68017024428184c1004e007c25f800b015a056c0b48185002a05042838499028500560058091003e009c28180ad02b605a40c280150289050624c814082d305a40c18174830b140c04880270566007c14380ad0dd61b8c26084bf0ec2224444585e90c3218fc09741838a3e141c2608169093642920bac4c1097e05d4289849b213105d624d909c82d312fc0b485070a26439a0b4c4c1097e437c28f90f0802b002c04884c1097e056c24a8014828b130425f850e8287126c84641418936422a091c4bf0246141c28990be8247130425f90c70a3e42ea005c1230a3e1304283851921da12fc005814109324312091c4c1097e002c09981410932048a0a0c01f004e024428184c1097e0a1c1598891111618fc30c86c9025d04ce26084bf0266437429290da8267144c28690e08247130425f84d10a1a42ea084c9a115a5034e09c812e812312fc26080d30246140c37186eb0ec212fc26080d30a2a14840488123102e426408482a902d1042606984c1097e024409188131012042426281391116224409789a70c71048e28a852b0a424372069c0910266034c4098122827b1ab433e40d3898212fc09980910dc6007c0918809102e034c0ee826d11222854519813d0a0e0a74785413d853a3c32091c4c1097e048c28385131e45034e0848139025e04cc04886eb0dc61304013801f097e131440481dd115e09b43348a150c72034c4458a1f14660a2c50e4139909604e209dcb3d1672234c59f4139897e) (ReplayFast.packedGroup 6 0x7d2114c69b04510fae1eb83eb087e095c128842b12f900de1298251201600dc84b43eb87ae12142418aaf156e2ae455983e984a6094419f827304b63f921f2c25b067e402a1f0c85b11f90f5e12a825708ce114c337800907ab1dc44f340ab803a009405785e7015506de1298251036d07be0f78ee883ef3bdc1498ff8821f043c0fb9069051a3c4a1e5c25304a23e647cb82951f450916129825104890dce44383fc83df0a5c7f241c99e120a3482f40b7816e083c0e48a7c816f2da41b983d503de0f2c21880b714f907be1eb823503de109458643d795222a0411d842515050f565b4837314f219445554373885e08ce4948ad083ef0a7c1448f0483df07bc1208235154107be55582331631078e3458372839307bc0fb81f91dc502de0f18025005e02dc21281c8816f009401780b70392078e0f781f703c63b821e9ca930dda1b94129801d04a20f4c0548761020a056c8ff8b1d161e1d44353806b24322c4426f8b130b5e132487043d3841e0f2400e802f0d121a3c0d543b78dda1b941298251020a3fec82f8761051a02a478440b784a60094017825709060edc1298257016d0e9e41b83a6879b102c2098b02877f071495343bd8d4e174c36040fb8c7218ec42b81af07c103de00e802b01ee0fcc07d43bb84ae0954109847308a50ede47a83fc876b21b443382a913890ece3bc83b3119a19a433988b508861dba1d9c43f089222d4336876e864f2154193405f8d5613c402f43ad8ba249221d5c341238d0e7e3528c528737096c3324389835a232a1b9c6a70b9a1b1a196c87b10f20a4217cc4f112c5034e437883f063a0c92018c2bb00620d9c198913701a60be208dc2bb01c2046c63643258d5a231a18fc69b18f609bc1828662863b1eec3da82908143029c0508032862f22cc334866f119644e409f430d93c648ba185c877038a18fa184c46d109a1cda182c4710fee04dc45a8781052106b63a188b50ece06b2181c7670e8a0a4217ec7d3138a110421f917511921ea415440d588ce035217bc6af0aae1ed42d2405780ae0f8c271871f116d001e0038846839b001c0e642e9800e0fb20f4c00703d10b86003872a85a7001c1e942d1800e18aa167c0070765054e0038152859b001c25e42cb800e0fe209fc007027d0936003824c8593001c1d542c7800e0ed20cdc00703350b160038fa88553001c4294191800e0642153c007176d0a9600391e4853b001c35441ad800e06b2148c0070df100ce003803282f71ab40bd427d86de0cd203ec05100fa14cc2808641014a137a13ac88d078109b60398c7284131ecc40f41f384ba114a0efc00709120aec1c389310976085c22883bf006618043e641b989f61b52059c0b318e5039600380df0711036600380e513b9034e003871d04e902d63618cc68167308411d8c6a80e7308411a8bd6808721347b9400b88aa2f0a003c04315a6002c06c800700e500c615d8367066d002e003804304122b4a003c00700862b4c01889a0800f001c478800a8063002c51c800794ae010c5698007037100b64778160803f0d3c2408a16800f010c56981df00862b4c059800b01ea034c00f826d00862b4c0f98007016a2b6c55a8ad711a60d3c240879913de1dc434d89e6804f1a84197401f8016034c375801f090a0d9415d827d07ed007e0188027003e00b41cf426d890a0d9450d426b86e628b2003c00b06e623e4371801f096610ac136878b000d042607582f8812323848d7400b8122002c084415791de0772048c6f10dc6024434d81570086002c569856f0371082e2c4828d054e420a0a8c2af054a3bda082c9bd020a0a74150828920e10416082828b0dad050647c875f1139026e48284b28017050404d800b003e00b451e869b01f615ec4f341418136010c10540b98902258204dc00b11d205640ad86e308ce28f42178329088e083c0a0815080cb046419a400b898212fc0058065013602e40328269865210bc4778e3680cb010c56981b900ca010c569856f134104ee242836d095502e64ea806580161b8c00f82a900ca09ac000406582761bc437180650f2a0aa4069801f005a23bc63d80b901fe09a488090fb1ece1f3c5988af101a22ab2134c8ef0de21b8c0328795055202e425f84c10276151c13487db15ad09a606990fd04d21f245784269803e00b416982cd1eca42a40aa80fa8277010c56982a900ca02cc25f84c10a8a0ef400086f10dc61e5426288ef118a279c0ee89f7017219a4441813b0c72191413440b9803e12fc0168c7b220a03fc05c82911ed10b0e3b98378855312fc260854500862b4c06985a324760aa403280b48553034c26091fb097e15140218ad30152452c4d0429185a62b9a127c00112a22612069c0d300862b4a09ccfe71ff60a4c7754105a0be0a3c84840d3849e034c08289a081a70414069803102720a0e2bc8842820b034c082800a84fb108c310426995fe096c574424f81a6077c0488072802b10a400a424b835208ba122d00b20a20a547fc400788c626e4003423d86a6096c7a0422d91c24562113c0a902c9088e7bf8f7c8417077c56941f38d422b6a069c20b03e6164c069407380e62af20f9c6f10dd607cc3e1820b0016088c2ad804315a6130425f85450a8608b403981b9157a1304016848508ca10bc2558621064a44bc123422380862b4c26084bf0446))))) (q (q (q (ReplayFast.packedGroup 6 0xa1e035835d003a00ac60d89c701fd06de035825304a23e647d6828f1f6105ae1298251203a0a2483a413180d6094c1288fff20c20a2c846404580d6094c00e802504a23ed48058245006e18dc0228891111606dc85c83a10c061c34413883d144e28948be9181053202bc14381d51fb205ac09842998a0614fc92b90a083d7120489041cb83962aea099c06b02660eea0d2c46d10a206940f5428d8286298a12ec06b07e60fac24a422382860fea094c48b0251082e03581e387e60faa0ebc815101631ea05bc0b716262a9411d8b3683972644568418f88d605ba0adc2a116010556216830882530c6c43881ca80d7075c00e806b02aa24cc09488d10dca1e2426f83bd08720ddc228823280d710e40ad817903ae0ddc035415b83ae0554372801d138a138a0aac43903ae17740aa8581025223440aa81d7087231ec1ba801d005603fc2614155825210e40aa85dd0355055621c828d0872056c0aa81d706ee063a0ebc1ab0251063e21c80ed025223440f141558872055406387710252234437986e504a60074128802b0f2a075c07f836f06ee23dc14c862f1da2063c1dc8177106e1ae458c8aeb15f22c0479c84930735056e0ad84390de61b9425e879483933df411190ff0a463cb2035c06b046505e62e880ed0b29056e34b91b08253082c0f9815b11da10e40948155062d04a60ad820b08721bb4372825304a204a42ed85d70ec218bc254825d046504a60ad820b0252072451e41298416056c094843902f204641769139094e1072176c439094613120bcc20b02b60724260412984a609440bc88930251072621c8253003a094401584750c5e12a426582330d4e0c0403580ff05da07241e443018872053437986ed003a00ac180832324aa03fa265c43904bb223c12e44758872223412e8474898b0c041bd44c182be10e2146c37114721072006c00d20ea40741468f1c82b7082c21c84c102b6055436481f3062d1306129825103a213142658ff9052e130480e44cb898a094412981d1051a0a8c2609074898b094412981d11e0e3bdc1458f1d098322441378475041710e447584c1098605541058c7a898728f4260c4c111d610e41bb81e383c608ca260c02b08720dd400e80ff097912fe5708aa101a22c4225ec37711ee0c5e51e82328417094c128880f1016074610585891ff20a6c828414783a2051c34c8232839319bc89c40f788d6065407b8ac08273094c1288139062e072214ec29d097900f62f786ab09f600f225ec6950322447225dd2c112bd12de477846703d112c634b88b6895f2b3472288c6895b255442144418d26212c47589c50f0a1de4459889508821d548f4829088a3212c7b743b588e6239a018c48906ce3e9c018433182ee0882034c069000100c624482bb066209dc2388031054e08543d3403188e2122415d8451232200c217ec8dd076a212c17e4317867a0c5a0d9c40d03650a8623682a0804f234c01343bd8d120ef21d9c8df07650efe21383be89571a4c3fa407b88da01ea049c45f012507d645081f4886710cc3ea4299880e0a6211bcf83046d127e2138800814b17440528285042e085427e80e5006613648df449b8aa217441d8438988ce121c048433990961332048c8e1071202420cfc48711ca0ce20cec19d03b6067a0e5c25704a6072a1fbc33d155e0fce1ae847107ee0fca1aec47106b90fce12a8257026620ea084c46f02110a8612b825112f904ce21f81f307e604cc5b486070dda1b940d582450fa61d8409981f30872094c12b8251015218dc15080b7109a10b41e040b7803a00bc05b42a196260d7c59d424584a60914150906b051e42ba150c2890542420a1f9c43f08721bcc37283f308ea1a6c51c816f0f2a223c45b449596d2181a23ac1f3083b2da411943f383e610e41298251020a22345b4825d04650c5e129825102720a2414f8efa84bb1a6c51c83f283e723bc233825504ae07cc56a8439137e121c0d58ad90de61bb424387c304a6094455987990696416c84390b50516127c86b41ab95aa097435888d1083a0c5c0d58473046506ae468825d0d6206ac18bc6f30dca095412b8467060e121c18b8453110a15f220ec25d11a62b6212ec47511a210e437986ed04a6095c20e8b691632119c4df89cb02662be45868729069609741399139090e2d343e1879920ce0dc424f8aeb06122114580441d91a210e437986ed0dca1bdc4fd841c88eb234423a8491092a0eec1194495892210fc0d5c133046502de0d580b6826710e437986e5026511d646889fb08710fee526823b07f510e60a18a5287f72da4538414382862da409083fa87e310241c2887486bb1e2c1ae434f84a609541f8414396d20484015834f087223cc4ea84670d36050c123434f96d212541dd8ad1090a121c23a869b15b22acc56a86a10f32234c2de834f07aa27ba24acb6908732b4411c8a96886f1a8400f44319626193c587418f88e61a6c0c743cd879a2bf42078afa861b13c418644238ff2204419a43fb9576294c1218ad08603128c18085db147208ca180c3010de61bb419184a3037628e4494887d15a10fe621387a48603128c21f814d04aa09441808a39125222945d28ad087e312341f841cb8396109c1fe43f78c6a0d721f9c6f30dca09bc23988eb116e05bc3ca43f18f620cca1f7c6a111810fb645082b90f32) (ReplayFast.packedGroup 6 0x7212bc0c70ee20eb212ac7711389094e477807084a317d422742458f2222da105c6910415088e89983f083fb06143af85d500ae150a09fc8dd02f631ec3a2847311ba05ec08780330ece04fa0d1c473048a07f4111822881c7070c51e80d981c603cc00740d381b228f201ec6af0d36084c46e826f18f6076441f884901a5001623991b30d2a084c2f78005007a1e6c7d588690345093e21683c4840f065405f8ac101b2070c04e8206849b0ae40f5424580b6171c5d883b4846723ac01988730c35088e1f183b482cf1a6c0b340a5823202920b3c6af02cd07060de81c101b1085e46e8052820f11cc41940918d5e024202bc4730d36015c114805b020e138c38d83b482471084091406f8d4a01ba105c5510f3617bc10b82150416070c27e8a3a841700d400784d90c29080e40f883f008905c651e89550505034e06981a50cfa139c0b88ed0840307d44b641f78152057a0f9d0cf1e5e0a5c8414123870e048a0f7c2bb06d21e0a002c03d0d561a5410985ef0c7213f43cd85570ab200120f4c18b01b101e603c809483c7115c4f041df88e625120e6c77111a231ea0e5c78b103d024624384670d2e02420dbc42b118a069a0d6c447227506ae51c8ed5011a31ea0d2c71903471da400e4005800a0a720cdc005096d0646002844082d7001417e4091800a02420b3c0050711029600280a481430014050415b800a0c0a0a9c0050639052e002832c828f00140d64143800a0c1209fc005063d034e00280d2827300140ef40d9800a0362072c00501c9001e0028006826700140e64131800a0ba2087c00503d1041600282e081ef001416940bd800a0b4205bc005059d02ae002815280fb00141664075800a04fa035c0050499011600282c8806f00141634035800a066a019c005058900be00282a8805700140c84025800a0a9a00ec0050521003e0198005800a2da410581ca800b00bc002846d006d001600e802f088a10fc002800f016e01ac12982510056041437686e504aa095c09c83b720be02a440987fd211e0ccc44383fd004a1464286908b00fa4232012caf504e62c1200ec005001e02dc035825304a200ac082801d004a00d4446803702723fec82f90930b3616fc05681312116140c03a85ff017a26948e0926b110e425201bc02f087e003c248806b04a609440158105000a095c07b4035805e003c2348044805f10e400288eb000a003c05b806b04a60944015810504ae0edc446841307822ada007c06b03c604cc01780ab00d6094c128802b020a001437686e504aa009457e83d3111a2c6401a80a9001e1d84587880710260bec570825b000216b458885510a2e052c0a3403580d6094c12880350272043c89c83cd073a122401b81ee826700bc035825304a200ac082800504ae09d2094c75f24d900be21f806b07ae02ac1298251005604140028257110e0ff4035825304a200ac08280050dda1b944758761015200ba07bc373079902ae105828c805710b40154037816e00dc579404581ee088a01bc33f07ed00ae022800500560fdc05b835511d62c72015c005112600ac57e8005111e00dc035825304a218c40db820101560e8444484271fca3f0c80483db160502ae035825304a2401c834828f2159011600284a107ad00de002806b04a60944101803680570014035825304a200ac01bc8930c6100ae1018ed109221072002c06b04a6094401b8045000a02dc0158636800b00140d54037806e0116002813304b900de00281f3000a050c53181ab000a01ac37686e504a609441228761015207dc31b402f80d604e415083cc805700dc1018044800b00ac035835d07d602ac5b48b19000a10c4372801d1096271c200402b800a050c035835d07d602ac5318ae1005602a43af812915062bf412d83cb02fe05f45898451154100160a1806b06ba0fac0558a63005600740178005015204a40d18451035100165b4806b06ba0fac0558b1915c200ac129801d004a095c05782b3000a05540ad833f15e648341e686b902d5056e03586b9006d02ae5b4806b06ba1bcc37686e50dee094405b80ab006e12647fd86b902b6096c21a40ab80d60d745b4802b0156080c768806b07d608ca055c06b016e00ac00e8025015e04a43af80ab048902de1a883f68157009400e80af0ebe02ac5b480b702ce2a4205bc6bb016d059e5b4806b06ba0fac0b384510c0d059e580801d005e06a459b817f036d04a600e802f04ae09442bc81a4816f01ac1298251215200041479062805700ac035835d07d62da40e5402b80d60d741f58b6900562b84575824f04762a6a015c25300d60944143863706ba0fac0a182570056298c53888d714ee0d3c094815514b629841f48a5e80570944129806b050e18c41ae83eb04ae0554127802b1012271405b402b80d6093c0158166849f0944129806b050e18c431b835d07d609bc63d8891101204e412786bb09322c62015c01d04a2094c03582870c621d7c372828b24da0d7401580ff0d2e1e242f08c1c850f2da41fb8351050e01ac1ae83eb04ae094458c815515fa096c14c8293052a0a24779429984a6094477382ad1fde0a263af843083ef094c0fb8289053e3c1a0fbc25304a207da143c06b06ba21441438c1b07ee271c03583eb04a609441a88afd097e096c76e82931e7d0a2e035835d003a00ac4e3845101fd)) (q (ReplayFast.packedGroup 6 0x40439f86428213177405b881e81d70ddc2ee81ca8033119407581090e5a00620e5c183026e0b1c0e542ff8902228434242ed84b63e62066c0cf01990b962eb858a8593177485542bf888e1c1a152c83f003909964778098843b009415a82ff043a0afc1528265003901462ea805081770d7405d824117c50a2602d831a81c30a9407040bb8ab602ea0adc6ef02b50a1e46e82c881ef0f3c07b41bf91d60a1a071c1bf01c506de21781b68507234c1764043885a010a0f7c55303dd04ae46f812a84f321ac144425d84f2171207dc47f01f5019e2408066827311a409c41a588a20a0a05dc35d034a16ac2d685b3047609045f588eb00a202645e7405189e21d7c2a1825d0606138c38d80510d9a23ac457882301760b921b0c47908f6321a1aec03b069e069465685b3196909762f786ab09e217543af922f10c6150c26b825d016e444a0e5c8eb03950cb62eb851a82f723740bd432786822fd218fc773063d06960d282410fd600ec5f18bd914722f5c1938bed0d420cb45f5834f91d60262196c77303c10c9e46e80988587115c1d541a58fd600ec63e8cad034a28e404c8c6b11ba23ac7c382c3196d069601d88d101331aac002869b1da23e8463d826f0ef606a49038719107e17dc1758557034a097404c4249849221cc18642c3858632d2191c45f04220e141f0431f868a1fba0add20902b50c5e2568a3c850b222431e424989e20a1418b40c5818a092417d431789e21aac28d82e513c60c5a17cc0b105f10c760a88f2e849718fc31c92330bde092a18dc9e511f5082e355820a811713e404542e589e244ba153c051113d0a6e45882e5113101462a1854b00a225aa0f9c1f3054e3c7414d9074861319e41844319976246c2096c54b0a8a04b427143178ed61f0a03fd20500fe0aca184c82d08a5038600780e122f10a8615e82a0860b1a4c1934101909a0402181c54300a2152a09fc0bf085a04fa180c2b512b504061e1874702010bf615a81dc85eb13c420142f188f611dc65442ed8b7a10da175c2150e450916238884904890b86237800f01c2064c11741438d3621cc170814280db19ac03642a7854e07ca174c47b090226c2125c66b0bee092a102c4fb04090b86434888105c10b9643482b485c30ad41da40f18fbe258a058c1c30161038607080f084570e3441d401f910a09ba00bc6b1002e013400f822b033e1ac4031804d170a234c5188b8285a710a43b1884d02ae23a4175895884571ac400b804d033e08aa168c39721ad08ae00f8b8512d21ac400b804d00c628c45c18463085e18845b8848111de05843b68b7b02e62dd42d9827300ce41d43b8840b02ae2dca00fc6b1002e018c0268239003e28c461a88d3033e30da00fc6b1002e0134031823908c6067c2178a31186e188461a86a1184616f400f877111de055c3b68c2502e6309c1398786802f08ac00b87eb05330d9424280d484570a64157846f04562df434d8ed1147a062c070800f059e06e4288887302850b3e32780948533005c1568298856713f431f4299848611bc1158caf055e03d47688a3d00ae062c070800f0532144409f80a109f20aca14cc64f195506e60078511111204fa0a3c7b1083502c60df800e802f02c40da80b108de0a6435588ef118a1a6c7688a3d10860c6463d826f026e12cc3fb8143002e48142fb816d110a051c0dc429997a202c209fc00f01423b92058c7eb027e061c3f58299055e11bc11580f512d202c45be8b7b170a2dc45c185b303c21dc463d83b51da228f43278881031603845bc8511001d0ace44585488533090c058c7eb016232dc09fc2af1da228f40c580e1001e070c09ac86f027e18fa058c46f055e084c45c81350d363b4451e818b01c2003c0e184fd0c7e0c2c43980b1091e050c229888105ca0ed209ac2af225202fc560866b01c2003c0e18f4a80471a6c1488023229644a414c8cc3026a119c3b68fa111d210bc1948319090a0acc4ea803310221fec40581df0e8209fc30e82cd815a18ba159c02305220a644748319085e119c04d429991de0a42011c69b0522008c4ea814502e1008e14881b5118a210c34d89e72296008c4aa857b11de2dfc14c922500a5008e148846711de272c34d914b13ce06d409a8ed1118a005c1378b7f124e0bc425988910be60acc13f8630802f008c00b81a881ef1a6c07b429196d20a42165c4710fa507be47584710f1607bc0c1412b8f5e133c91081d9076610fc4338075005e04aa164c13700e905c62288170858f20fc05b429185223342162d14f08aa11e415c839910c103c6078800e85232dfc1218cb0821f1a6c0ca884d085a256c17a8228821b1abc14840f7858e123423982130e4a2374087826f18f620fc424808d01ee0b2c8cc810d07222554114410f88e62374137878f021e20fc162403d88e620cc01e42c791ba04dc0a187f7058b03dc43689cc851f237414742b58f221e0400e42b386920d8469642af88de0ad2156c42f0c410aa63cc81ea827710bc09d42a7855e1cba150c5590c490a7e1c288aa853b00ac88b4299847e2f9a14bc77112750a560688f38845b121c11642938d360512055c6af01550a4646e81370157232c43380aa851f07640a1428d890a23e48af428b84b21d5a0a3c14702b618e2144c38f092d0a1e30881dd109a10b4017827590e6226212ec87310d2) (q (ReplayFast.packedGroup 6 0x1ee08b800e80130024659405581ba0094058809d041900260c4836519ae002403d836700aa101c14784130272325202ac36711aa28e423d8c3306be116424e899b133a267c0188119223625244888ca5044a33440788031194a0894668811906ce0aec23888bd10ae0cac0d7877123660bec89b8ccb00aa031c06e80850162087464a41af8fda1fbc3a885ab061a32fa078c797066a4b043ef86ab097603c2091c5d7044d01ee0048a39035e30cc20984590d0e084446a88a1190a0a3c64a83f9024601ec66881771996168435185ed1482252443f82210abe158c0f041af86be235451c847b1866116424e899b121a446c23888b9190a1e6419785a1117a1a74668885707f23294247827303ea0adc21d83dd035e0814036863d0bea0c0418440098012335a069c47b1239002623d88d504020d7c0698573049e1274203828f18e61dcc0058009052a3252127c57306be26748a7894918e630cc3b980d10d0e354416c8221192a09640bb884d049d034e1af8a3d1da23d3c063817701a61e741288c730626325214ac46d109a0e1c045844b0cb61292128ccef04a217e40f1425199de34cc3b98d5081a73b440c580d3013a094451e4201854a0a5410042a591aa11ec51e8f4f018e32146398c9508ae1dcc00585f91e750a6e0e2820c840323542b98c8518e630cc652834d0f32080214ac8d50ae611ec6428c7318660d343cc87730572034414a840512da1a8c4bb8cd1062209c41df42018572080414ac773052908763088471040a087415a8f4b0cd6256a13ac47104e906260c48cb2803b237400e428f881e32920acc15900010a1e22a914f10560e543ab41898312043466c427584ea0a6a13cc42d0152448a086c8dd0219027e2eb809e8313335c0c4853d19b1094621381c10419062666c827908b21a1c10c821106ca02cc64280d106b21dcc35784791e7225d44898943044223740e78ca50312332c4288251192906260bb81810312325465f842d01ad09e66198365007a318c6978d11147a3b4460d80570ee6031c0f48d991e7202744ba89430312362c047c5d7011d06262d7818884a30e1405982b906f612bc12d82731cbe27020c6c18d0332003a0fbc5d703ed007638488712332109c33886690f7a1edc13c801d1092178c45740bd8f6a02f40a9814b04a1076615e89fc821b04dc23881d9021a0a3c2238287234e0a9445842878cd61e0415a88a9050e20d21b4ccf501a2313a1b2cbe9145601865f4928b133201821aac35518050d769458be8864f0d741938c0686bb0d341a28bee86ab17e4161434f921626721a5c8a507a20ad2115c2bb091208aa18dc33b04e20f7a18bc019005619346624303974e032c67642bf83ba2134236855308560afc3b142fd846a30d2146c33f0e05071e236884d03ba10841c3870680331ae400c4157857e055a0a6c14d1479006612081c700560064326816705190066120801885cb10ec1d141a9a40e0ffc0d44123909a048a00cc01905ca00ac326802285cb006449a42c988ce086a00cc0190056193466a40198032071e01581c68453116c1aa841704b6354416b80c7087608a200cc2c900320b94326802b05fa0c0c6b28c82860716cc0138799148a244418f8c710ca20bcc66442fd994e334c0d98c9705ce191466642e5843e0b26015864d051b08d461841cb8846200c63d4019805600640e3c64d1961058e3d58820828f1fec4028c7a803300ac1bb816308ca23e40a38a1922be112400c86670c9a320c63883e51925058e1bb8235005623e450c84b3084a30c461b8c250366309a0a3c36f0519027e08b809e80a31e143bc8036805701440158be281ff23bc3bd40fb81f623644698c0881f7307c46b8c0680a3014401580fb17be03fc46b88d9028d03fe07d80ff0fd5051e5f6814717d503fe0b1802b01f62f7c0288bed0d4211ec0e38beb0b6600ec51c8bd70ee60d644f7879703962f84002864f17c903ee028848501fe005c07d893483f3175c172852d02da17c20e3c34f0075027e04f816483430604660416380260142015c02b002e01443f58935090a03ee4628763062d022e24491da80972d8c0678c388057014401588d11e9200ac07f804b015d00ae120802b02c603fc0288c9b002632dc7c386550ca207e46558caf0bde068464583850d5613c407d402b8482058c07f80511da228f406d86550ca232ac657802b022a09dc0e3809f011508a640e8228858f0dbc01988eb0f5a1d542ee882082c703fc01d40af815e235c46c8cda815f32d44698cb6809701441b781190f6617740b2816303963dec02580ae84cb175c18641cb82320cb20b8c2b71e8d03fe6b280508063046401840bb82c6059402580fe80a302ec0cf8050820311f4139852880a304040288be2820302ec028823504ca30b2028c05117b202ec028823504ca308a04bc6b123fa2e0a028c05104ca02ea028c051017604045f6809711a62faa04bc101179204045f689350d622fac2d980270f322914488831f04da0dc447788c5012e069c5f28bdb03020d2c7da4101846a19444628c2e80a302ec028810111e60262080cbd9046a308a075c5dd000101463588051002e05c40314051817623e402880eb012a16b4132837711f21ac413686b9067e0b2204bc77b0cd219ac2158611109a2314233837105fa025c4398447112e) (ReplayFast.packedGroup 6 0x49a09cc45b000a23ac030803f0272055c6b78d6d189e0da447e894d12e6096c1468d1f06de12240ad87710395056e22d817105b9055e03080050272055601f81d5005e02d20a5c00502961f7466c414b800a04ac0a54153800a3dac7688a3d0ee205dc0638e4082970184002803f03aa35e40178d92824b098419040ff82223e52030c06101fe09b2030cc95000a01841bb80ff118a069c1b2846711e628446428901067e049207fc061000a23cc1bb84b304de00cc44880fe80c3012400282c700c104f6475836f0d2e1e242f0878f040622ba092c80d05d901860308cf51a72096c68f833f180a105c15c800508b63dac7b784510ee220dc6b782d702fe1992030c049000a3dbc7688a3d00c220dc0bb80c7190a31cc64a841904b6115c0e383a881ff17740b140bda43e241c0ae40998d2e0eb2002c099000a02e621580a588ce1d8c42681568133094c002408985fe290202fc4270535010622f8cb8800b001465940078d2e03fa002ccd7000e001424880b2800f001c0028040800f02e404c8491001200142b98cd903da022465280a5192a235434b83590ba2046414781e301a6267c66889110aba017c3cb87b90f7e32fc00387510fc9029646a8c3306b210241c281e301a62674668897f014a06846654089813233640f68be901721244004800518661a5c2b98089192a107c3be408991aa0d64209825b0016266c4ce911b229e25fc05e82b708760e8c0bb81810112332c3cb820b0b3e2302044c1190ba2122424d85a3084e0cec06b8088817b1d5c12b82d48173026400280b906b215cc66c8c85194a23541f6899b051e12748e3847b1a5d02e609280990922002434b8005190a02e464a841f070e02f41fc8cd0817b11b415c8cd911aa0d642d08a41229e02f205ccc850572336446a81ed0e52124400483590ae602e4668813d1336002a09ecc8519b21e6446a81ed223625dc46083150d3a040c045c551011502e615c88d511420d6435185a101722904523914f122a127414382570865049624880050091022e17586ab0ba2126c90e815b09fa022a05ec95b109a1dc414583c080b711b435686970aa2174400882eb0226045c072800f2492160c0fd805b0efe017405e814b064a233c45283c680231ab434b85510ba2495490e82eb05ee13f4072858703f6054c0a585f5002204f204cc49102660022045c0e524910016239816f198e335c63984910ab60024020815501160d643b984570922156c00481d51da228f46528cd9018e104446a812501a632146688119000a015c665865303f232fa045c08b0922156c023800881171a6c0aa87730922156c00481d50116336446a8099000a1aac0c18387109a10843a54183947a031c7d08ed110ee07544218c95240e17dc20a8285024a06a42448c84811705540f6847304260d643b984570922156c0048a3d19b2334406388d50d46101420c849d133a453c4bf822905b60adc04541558922156c004803d008d022e642808b1929049622b8354821311cc333409391d604dc022c183107e0422017c00906ca024c09288eb06de3254216884d03ba05543c28447089a0e2c01780450cea0cca092cc730312024c0048125035e102465241af994a0e1422a825b035e23ac6658f710fa506be47e81810f4106261b28009012630cc08ac69b08e6445c51e803303d21eb408a827b04f90496004809306ca062464a81af0166104c1b781af084e23ac02881890382332c1a8825b030204920e5c5dd041107066218c5f188e096c1a884131ff61f9c0ed87211f5e422c3029092835f0dbc34d8473222e28f40f4809d022a09dc0b281cb04f9024e0498c84829323f40c0894b125a3302093cce30d3611cc88b8a3d1e9e3dac0bb80c71a261dc472a409386ca00240958149012633640938cef19d611b4475842d109a06fc3e986fd1a1a342467d84db10b213242078cef04e60702093c3650012052404981af08b21a1c108812b19b2228423c8341057203444758c95085a07743b882db07ce25d41c189130662049a0d7c1af025633640e68c4708da23ac216884d037e09cc3e986fd18c2317c62a84db10b2132420781c1a182391483641af98963d3c699409386ca002404981cd0165024e0a48479001204ac1a082b904021a1c06881c1114206bc049899d058632941c2827303e90706068821105720d0422a847900121f146af83850812070446d8a4923ce087419183e704aa366210ec0d10572228c139825b05aa25c44ba8925125a244c15883a511fa1bfc41c41c185720d0422a82c3133a453c0e0420181f230ca0fac2b9068211e44bc8987062222ec1ef40f988aa0e4c34d8473222e28f47b78177018e20dc3ce81c701f107362ee869b08e6445c51e8033181e07a20e3c2b90682260c4bf8973133a0b6c0e682c282930d94004812b029207d447581c7192907d663984590d0e11e41a082b901a233644508093035e267416188d100a2332c47e894d12e6070612d82d4835f0d0422c821112920b14110414986ca0024639814918663d3c64a4149829230ca0c4c8eb038d04e634d8473222e28f40e081e911d631ec3bc87850066109c09c4051884e271402887e882931a6c2399117147a07a40e080c702ee11544758c7b04de1dc441b8f3912e224b407c87850ef2101c0198139806e0522004c009198d)))) (q (q (ReplayFast.packedGroup 6 0x212c0ff889a822311ec23b8157003a037a03cc6b7000e004c08880950c9601e2080c09503ee175c90f89c880f3082c02d401380f2001c0098127012a02a42f3875f0a6e23ac2a685fd04c2074203cc10100f2004a093c64f02c5040600380130d6e049a009c013020232d40b1800701561ac405986b70c9e025408881310d8504060098c28808323f425c804081d7104c0ba4013800e1ac405980ab02c603ac36186b30c8a193c35b805b012a02a4009875f0bce040413089c8802708ec35880b302a2004c61180c310de0992009c77306b2004c19681570f2e11ec4f740eb82c6001c32786b70222025205ec33f05720a3416b80c70ad2057c483800080f3001c05586b101660dbc07c807904b602f4075413181a223f43b9894d12e6354207cc0a901f104462ef8110824f17840884085985202140b1411181561ac41bf80b281a7245400540ab991608ec61240a791ba212c09880ab0e361862046c4550812034a003c08d000e1fac00380a700560c5c04686b100920b9c07240a7800e02343588138800f3d3c0468393014e001c322819d02c5037e64d823b184d029e046819d02c60b3c0468127033a058c21680a70222037c09f812d8c8a016a088c42d0152083405381630c8a016c05881110bae13c4096830c82af055c65b4163985e08ec657415d931a08ec4c7415b8d423e1c0abc23b186d054661a823b1969016e02d8cb0824f3d3c093414b995a090c5bd413d84862dba053c199014e083a093c08d0fb1029665b8243170902361c980a500221184046842b15850236052808c824b2dd411f8bdc822b308411c8b6e814b10a4052410f89e2152a07dc811103231ea074c0e9063a3c72074c0e90f464072074c2a302a24142072cbe50c8a2f9a03ec55100fa13ec35581050b51037e16081110aaa037c8bc40b986ce0aec234895680230524008808d085623bc05c408d836a24d2008c08d0d621fac09c803b0af21c9451c80fb002211e45f18beb17da04945eb408d829604f2008cbff024e3022003c011000e006647982be800f0234008814919a6001c662801901ca0b4c63840e581ca10a42d987730d660de41838cd481cb23444698cbb090e3352061cc21186e30d42408124817312cc1b880b8811b0044046842911de213413a80b8816b120407483ee815f284c5c1408d8022001c015408b85fa2faa008c011008632c411d85791861006600c8be68087010c00881bf0055017615c833f1185015634c817901da0c62021c5770023004402a804319a5015646c8cb100870454015842d11a202bc42681b0802300446698011008632c402a8f4f00b708ec6184055862e2f9a021c011029232c41a6829108da213406181f1096231c44b78cd50ee20ae422b879906f210140f585b9018e010c01d810303ee32f2008c01100b632d40158055040e090c5c1405b802232d40218055847630d2021c18f00b5004602a8011005610b4358884d060a0574021823b009a30bc02e82ce808710b4426815d08da081c08780430d3606541da871d045e02343ca84b52426155c3a9405580aa052202ec4f10bae09240548545022e044c0f2818d07890046358805b002204e202dc7eb0b0a1f62008c42d017e174442686970022045c089818d01ca003c1e2805d2361015604586b1109a056c01d80bf060a10b40ab8caf193611f402d80b502ba32dc0928c6b04c6015432781d9027e02520aec8dd0361016e04581f11f0e016a045c7eb1e9e1f6202dc01100b6030c0818cb702a631ac3cc824c80231aac34b80110115056e7a7818f0055054e0a9834d068231d20a9ccb5068a31aa0a4cc790292054c16980b882af2134236842d070e0c2c43b83bf0e8e0f0412e889a82ab308c11c8b7082a731f411d8f4f1845052663c814917b2052e003831682932f6409ec3170d621fac09cc18f009104de00687d103e504a64698125868a0492093cbef0902301c1938124822b234408a41258d421e643b989d0822b1a5c3bd41018bce153203dd00b0fa2241c3e090af1236182203ac1bd07fd011e2e889fd00f6057a022c8e305ee01d4910401584b631ca004cc7304b63252002c00500120dc400a89f511de002200ac00500120dc4477813704a61e2c0224009801200540234009800a002404cc37501271e2c0494009800a00bc002835d11e20022030c0a915c500be07787930131005651c8005800a01842bb8061000a23ac15f801503aa0014030857900910056002806111d60d7400a8579016a001403088eb06ba00540178cb281f3179c0b2406586de1ecc0324061800a018401f80f902020614059410180c2001401f80f919ea07540178d0281f3001407c80b7022903a688f8100816f1e244758697115e20fc4e3878f0bc21c9c60e80b701d204a440d411580c2001401f8d3903aa00bc6a240f981f2001403089c7183600fc659806102aa001207cc00511d6018401f814b01f21a5c0c28789027a22bc41b81150f3a00fc17488a1190a1ca422d82b9194a096c21e411581f21a5c00288eb0f1222bc41f851d08861e3c0a58061007e32cc21385e1024a096c209901d016e475401b825e81f3116c0028061007e04e407c8d6f1ada353c1c28115189e1e740a4411580c2001401f8d4f022a054c64240f982720184002803f03aa00bc6ab80b500c2001401f811501f2) (q (ReplayFast.packedGroup 6 0x30aa001c001009605440068c2508d2017c6188043017e0d9c15d805b001e02c41af809d013e13f404a80c50102000c31f405f8c3e192c02b827918550036000855b01ea003202ec3670da1016e07380b880a30854115401187260042025c0dd03b100fe0ea8316803f11440fe400d800200bc361400180022314006801f000e319c000842f11f200fc232808713963194634866704e6102c83a83d905021d54074403f800200fc08a401f803e003463a8001000e319c217846711de086c1838ac318d231dc632840b04e61e6416840458ab21d4a006c00d00020114025801391e631ec4ea842f02821d7c0198a2d0e922044153400d801a012c00088ef1f4228f40d188e918f6004c0c281d710221d0405681c90129004e00088ef08ca004a025c045001a00044ea80fd08ce23e42178007008e086c480825b203a3d44205804b01a20c0a025c04b1891011e5b9823918490116006801f84d20002009c42f01350036000803f008e004c1088045003e00040068ccd08ce10bc0cf80511586333c650884519010036022864f0002119c003842f00a223bc561890102e60254054800c80270114000842f033e014461b84671586004a022c01f000210bc003846711de086c480804504b6407404a840b0c96328a02bcc310c8a30ba00fc007000232443228c93033e007a028c42f00be071443b83bf0616120c06480a9014601d42a79196802730d46118013184d007e233842f04362b0c00f40478002087c0008ed1147a07a404e800708ca10bc4778ac303560a0409b4045885e035c0548649041a05b40e9401f9932052464b8c8900271e6405a40018002007c6354001808e00040098ed11836001c0848045003e322c657864f012a0144019823310e613dc0ff863e80a32ddc2da8a3d018e3b440bb8cb506b601441898c9a80a3109c02f830b0a72042c1c08068808f004c000801f0522306c010c645195d00060098ed1147a07a40008c1b00ae007c0108cae808b007c0008cac8073116c12d8044803f007c09e8013003e000460d8ed1147a31bc02b81e90043193c04a809d011d007e023805b003e00840098ed1147a05dc0638039026a029423d8457023e096c209849d133a453c4bf82e505a900e651e80c71da205dc60d824316fa115c0e281ff16ea08cc23b840917060d643b985b303c601444ce89230bfe15b2010c00704862dca00fc0131da228f40f4809d008e036c60d80071f4202c451e80c71da205dc239869b026a083400f842705e2101c22b8021012a193c650835112761f84028401f9da2062c7d085110372007a010c457193232441a8849d1336446c01c864f0041016e000814b0002001c6478013008e3b4451e817703d202740e1805a80a3088c028405b88ae08342038427193e0d4412d8385069e014623b89ce808f090c0288047052201563228b7c80a3306c00940478026306c000801300ae3b4451e81e9013a0144664864b008d01463278047811e025200ec3af0c7e068c27e80d92291000600e8001027a31aa022c40b0749008642b8511012900060008185002500060098021183632bc0038109196a00745bb85bd1916096c00085cb059d008600e8243000e2dcc00981090042096c6054021803a004c1218a3d08e6001c0848b731c9a15ec25883810826223c0ba401d802605bc221812f0316219407681970ba227f402380a100a9004e3ec805b0bba004c08c805d0042007400386b1016602ac63e804502d608447c3805102ad0116361812b01a202144a3911b02c60ae47c381570c9e228424080950646230464d8797008a04b202ec05b0026017405b805b8026040c00e802102a21f6408c8c7d02a61ac405982b900ca044c08b8007015601e43618041195e00d402d40798026040c00e81510fb2046463e81530d6202cc15c813300cb3e1c1548cb680bb173c3804045838a0bd2010cc29003b08ec3ec8c210026001c612801d0232308c23c82b90682004c081800704b6104c161899b11d625dc03d830f00ba053c13880df084e04da00ec01d185a30d46108007184a004c08180210232308c23c81cf01be10240f1899b12ee0172010c0c30041007600e87d880430464611401d816e0074099815a803b1ac4059815106b2004c081811918460ae41548133186d004e3ec8013003a011401086b10166001c05580651f0e00740098c29196e31f4108805189020644475885700a222fc04480de80cb00740098065008b17743d781bb05c6238c02287591f56206a032c01d0bba00841b08079000e1ac405980ab04761b0c22b85051846104c12d849d0bf202f2010c01d06de01e407c836f0bba01943d980bb0b4600842ac874d0a2d016e419843f014d007600e8c2918d6001c6458cb500f21b0c06887730d6e117400981010d861adc340864b00b617bc34984ab109605dc3098221098e217a00ec6b1016608ec35b815100f21b0c3b9801d1846030c088899d133e453c4888f39063e031c3cb81f7012a192c0bd805a822311e40a88007001602aa00ec6b101661dcc1ac86b7000e02ac00981110016266c4cf911b12221fcc0938131007200740ab41318e9e215c21382ee824f1adc1ac800b133e24443f9874f0fde1e5c4cd890d2236037c1c28409024e123446e8833139a110c42b831a824f055c0ae803900b6215c35592510956) (ReplayFast.packedGroup 6 0x56000800b0042006c00f8013004a06147b78f6b106e1dc46398ca5198e047c00a80cf124200e2012c0010026014c4688041011a329200fc0010036002c010800703de004c02988d119ae32941b1808c8037002c213801b02120094000801f18e5006e00d8006804b23ac7b78f6b006621243bc8755006d0086000800701ee336200fc38101d5006e34d804a800f26640038f4f001b000464a4007800e2a540008c85001a2a54003400d8002001c0068013030a11447b58187198e332c3b88c73019e3ce400f897509da32fa009c0011701001e00389990023000464240079332000400680110d46335c46a8007065d00460008cd9042e2e02006c00d00221194479876d147a2754149874104fe28f44ea82930e820e4c7d08267055610bc474801303ae0b3200bc8ef0005004600689df001a00041c98252801b2664005c0011965000e0388001800608ec120800117921ae400d8001000609041218b50800f291c48a80428003000c12186b90016000400b8b7f09221ac4026916700a9000e00386b90022008401280070022008410c80030d6235940244003800e004435c8021001a08d410c80030d6201245ec8bed01160b24016879900ce264a010c2191269004600380110d72002c00082190d620134169804680231ae40008021055a0042010c00700221ae4005800104320554518800304721ae40058b850002005c5bf8219015e009c521898905922dd442c802e8023001c35c800b04321f62003c02b000e00448d680070d72000451880208023048401e801111e600a2008c1210021001e0158021000e46b409086b90002005c4628056800f0084015805d00be00d40038ed102ee28f4063869b047e048404b8bdb00620d6c16489e7052e2f7201ac2990d36048411f809717b20f541414021805604843ec81210fd6048435c800122ce005c0108022805700ac01a86b900b62754479803f001a2d3c135800080b700ac02d80358d7200d4030803500231ae400887ea80570174015806516ba359402e82c90d72002c006808b18461e64613802d00cf02d4039406580ba00ac02dc6b90d622d9400580488057019402f8035012e019c5bf8017059201a4003805b005501a635c80071da205dc51e80c7006a1a845b98b7116a204945b78027081a0e1422d840514821dc44bf83a70769019e02f803500ce03d400382c90d722dcc5a881b30249019e01f8b5080cb00d43f580350d7200048b38017175619140114061852623cc000802880bb000c61b805d00c208fc001805f17d901860018cb680bb1ae402e80031709017e35c8bd1000101760058003006a265a02dc6ab0aa2119434c819b11de1e3c17586e910e613ec03e80f30495014647580288097091408d869b057611bc109848900a2464441d82e1020a09dc08e81ac807b1ae4008c1870001000e01e80110d721ac40248003009901061ab836318e900d635c801a80631ae40008bd680571ae40158017000100462b886b90082238435a8011007e058401840118022043435c800700022f6a008c04b02ce00440f38bc88023012c4628219072623842338487006a0c1c116832905922f645f281b706e2264c2dd818104e600444808f968097024401f404181220032014c02902d1007e00f80328077032c11e401f89e6007a014c029034900de2138037113900d619489348063119c1be89f2805f102c14f40118022096c5eb4025816e003200dced5001b00fc005801b001a0dc41b58377000e00440128be317d600c45eb4025801600fc00d800d06d600441bb837117c62f245ec8beb17ae01044628be4801b006c0178367000e0094006803f00162f8c5f58bd717b600c62d9825b147a04240ac402f801600ac01f802f01c90096005803f00360dbc0088375000e00345f18bdf17ae2f6422a825b008626748a785dd029a02f200dc00b007e006c01580e480372314018801b001600ac01f86b117c62f9c5f5804917be1a7c2d9802505e62f5c1ac877305ce2f6c34a847b011a27bc5ee81190f2e122407f8337066a110c13b829c80632314017c00b007e2f6400d8beb17c61ac40248bdf05e611e45eb8129004b041c5f6401b918a1144006401180222f6a006c03b001700044788003800204340008003001600bc656400b800600346578f870002002c1ba8cb506ce31f465b832f148a24443cc833d0b66193c3f88cab0c8a1d3c05485d7021e32c2006c0031f0e00040058375196a0d9c63e8cb7065e29144888799067a11c401791b3195a1dc42d987ee801700040058025001604640918003195600343278cae801b0004005811900960aec238801b10960b2c34991b3018a00d402d834b09fe1efc3ef400b800200bc0018c7d195a00040258471021a32dc7c38093196a16cc0058caf0c9e1914655800d1961000e11d8002803711c442580c50c310036006801b0061016e34986170512184a021c455068e26b2001c00301320002001c00111e2000a018c5f705f1009607785d100b9000e0008a3900050036030809f0049000e001810d0001000e0018c28801746cc3b88066800700343618151186e11ec00180431862002c611802701a6291a005c47b0002002c4cd911b00620464000836701e20fba021c5b302b630dc000861f0086308c0f0877108e246cc02b404380020d9c08c864b0246))) (q (ReplayFast.packedGroup 5 0x1402640018022000400b8035003e000c5188035002e007c0018121001e08da001c0410006006409088f308ce002c48080fd003a002401580311842102c217813b00763d52004c0190006002c00e812101fa23cc233890106a600247a0400b91e600a425940038242000c003869b08e6002c8a583f5048e03ec0a380150045000e00c812101fa0074020833d11e6119c0018901004e011c0048dcb007a0ae422f8037001a0b54418896c8033006401f401f802e048401a89d5001600d400b89d5046d0076090801e802f004401a8005003a0094479826b000a007400c8005005a275423388f3008a00bc00b80fd00422404205825b085e3d0a012c00500220074002801b0099004601a81d500220014012804e807300140284025800a0754028401f819a00840124011806a23cc01a89d508ce00140ea8a1100a60afc0088045008600b400b802f0042007c1c2840d02fa012a008c2bf03aa014c2338a1113aa08c4013803d001a00dc01c801105720d0c067845b18f609bc7688385081a1dc441b81771831014e002829300c50106090800b046d00fe0908f4f00990086010803f01a2007a010c0cf0196008201dc33d069200ec020400380220db402a8053094e000a029c053090a356202ac8ef08c24084029c36d095210ac001404991de0122014c8f3085e00a45498004802f00bc02280170086121451e80c71da205dc34d89e711de03543b88927067a24ec0164017947a031c76881770d36011401783850816012c0168145002d012e22d82b9067e096c31482d4800300041b240498002014a023c0010e5101160008ba8808700045ce40418002338a01fc001177900f60008c328073000466340378002329201ac00119ad00c60008cea805f00045d1402d80022e4a015c00119dd009e0008c72804b000468140218002316a00fc00116d500760008b5a800b0004002401b8016000400380230d360e7c5c0400b8036001c011869b073e002a00dc007004601bc000800f000e008c34d84731da20ce451e80c70036007c0f6802100a6234400e824718e633646658cd70082331c02285b70ee61a0c3cb8660804308cc01981ff0409007e0bd813511ba038c79e885c80370004768818b147a001c01181df030a036402980771112006a00ec0e306721a643558551040a0bac0358881114a007200ac0c1076100260008008801f001c0118143000e008c00a82af02360cac05882b3001d005600380230286001c011801500fe28f200ac00700460abc23782a1016218fc16f806d222e13f400a401b8386020c31f40158326062c07040079e9e001c52a88ed000f003400a875b000d) (q (ReplayFast.packedGroup 1 0x60028001009204840098003046d001600280128007006c02c400180061f1447b8000800723dc164800511d6000c01987550072001c24f82908007) (ReplayFast.packedGroup 0 0x3800100060012000c6a70001001e4768000800b1b1400040038d1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39463 : (runProg 6 (evenMask 217) (s39463,get4 s39463 0) p39463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h44 h79 h80 h103 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2873,Z7504,(R u1 Z3 1)⟩,⟨Z599,Z3813,Z599,Z599⟩,⟨Z1410,Z5005,Z1410,Z1410⟩,⟨(R u44 Z2151 44),Z6182,(R u44 Z2151 44),(R u44 Z2151 44)⟩⟩,⟨⟨(R u65 Z126 65),(R u124 Z3079 124),Z7611,(R u65 Z126 65)⟩,⟨(R Z984 u84 84),Z4074,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5228 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2333 45),Z6478,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z299,Z3319,Z7808,Z299⟩,⟨Z1146,Z4450,Z1146,Z1146⟩,⟨Z1815,Z5475,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6810,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z478,Z3566,Z478,Z478⟩,⟨(R Z1253 u84 84),(R (R Z4779 u15 15) u79 79),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1971,Z5768,Z1971,Z1971⟩,⟨(R u126 Z2769 126),Z7090,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2891,Z7523,(R u65 Z24 65)⟩,⟨Z696,Z3843,Z696,Z696⟩,⟨(R u124 Z1443 124),(R (R Z5058 u15 15) u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2193 44),Z6254,(R u44 Z2193 44),(R u44 Z2193 44)⟩⟩,⟨⟨Z176,(R u45 (R u29 Z3121 29) 45),Z7651,Z176⟩,⟨(R u20 Z1002 20),Z4146,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1639,(R (R Z5251 u15 15) u79 79),Z1639,Z1639⟩,⟨(R u45 Z2385 45),Z6538,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z353,Z3372,Z353,Z353⟩,⟨Z1182,Z4554,Z1182,Z1182⟩,⟨(R u44 Z1833 44),Z5538,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2557 113),Z6840,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3619,Z504,Z504⟩,⟨Z1327,Z4831,Z1327,Z1327⟩,⟨(R u103 Z2025 103),Z5958,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2812 u39 39),Z7207,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z2975 124),Z7542,(R u1 Z41 1)⟩,⟨(R u16 Z796 16),Z3882,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1485 93),Z5096,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2240 u108 108),Z6367,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3235,Z7695,(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),(R (R Z4214 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5273 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u108 108),Z6622,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z369,Z3424,Z369,Z369⟩,⟨Z1203,Z4674,Z1203,Z1203⟩,⟨Z1863,Z5613,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z6947,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,Z3672,Z546,Z546⟩,⟨Z1355,Z4885,Z1355,Z1355⟩,⟨(R Z2052 u39 39),Z6030,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2833 103),Z7307,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨Z88,(R Z3023 u60 60),Z7569,Z88⟩,⟨Z908,Z4002,Z908,Z908⟩,⟨(R u93 Z1527 93),Z5178,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),Z6406,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z281,(R u126 Z3294 126),Z7742,Z281⟩,⟨Z1122,Z4326,Z1122,Z1122⟩,⟨Z1762,Z5424,Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6748,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z402,Z3501,Z402,Z402⟩,⟨(R u20 Z1220 20),Z4754,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1931,Z5708,Z1931,Z1931⟩,⟨(R Z2677 u84 84),Z7003,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z571 16),Z3732,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1383,(R (R Z4927 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2072,Z6094,Z2072,Z2072⟩,⟨Z2855,Z7364,Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2878,Z7510,(R u1 Z9 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z3818,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1414,Z5011,Z1414,Z1414⟩,⟨Z2170,Z6198,Z2170,Z2170⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z3085 124),Z7631,(R u65 Z130 65)⟩,⟨(R u20 Z990 20),Z4083,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1590 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),Z6494,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3324,Z7835,(R Z323 u39 39)⟩,⟨Z1155,Z4490,Z1155,Z1155⟩,⟨Z1821,Z5489,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z6818,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z485,Z3575,Z485,Z485⟩,⟨(R u93 Z1286 93),Z4802,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5779,Z1975,Z1975⟩,⟨(R u126 Z2774 126),Z7117,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u49 Z2901 49),Z7528,(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z3850,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1451,(R (R Z5062 u15 15) u79 79),Z1451,Z1451⟩,⟨(R u44 Z2199 44),Z6274,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z185,(R u126 Z3201 126),Z7661,Z185⟩,⟨(R u20 Z1006 20),Z4168,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1650,(R (R Z5257 u15 15) u79 79),Z1650,Z1650⟩,⟨(R u109 Z2411 109),Z6558,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z357,Z3378,Z357,Z357⟩,⟨Z1187,Z4572,Z1187,Z1187⟩,⟨Z1837,Z5566,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6850,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z509,Z3635,Z509,Z509⟩,⟨Z1333,Z4844,Z1333,Z1333⟩,⟨(R u103 Z2029 103),Z5978,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2818,Z7213,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R u124 Z2983 124) 126),Z7552,(R u1 Z45 1)⟩,⟨(R u16 (R Z802 u15 15) 16),Z3888,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1490 93),Z5129,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2246 44),Z6377,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨Z255,(R Z3259 u125 125),Z7704,Z255⟩,⟨Z1098,(R (R Z4228 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1723,(R (R Z5292 u15 15) u79 79),Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u108 108),Z6662,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z373 16),Z3452,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u20 Z1207 20),Z4694,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R Z1868 u108 108),Z5633,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2615 113),Z6951,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3690,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1359,(R (R Z4904 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2056,Z6046,Z2056,Z2056⟩,⟨Z2842,Z7311,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3028 124),Z7575,(R u1 Z92 1)⟩,⟨(R Z931 u84 84),Z4016,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z6426,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z286,Z3300,Z7761,Z286⟩,⟨Z1133,Z4348,Z1133,Z1133⟩,⟨(R Z1787 u39 39),Z5437,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2512 113),Z6794,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3510,Z406,Z406⟩,⟨Z1231,Z4762,Z1231,Z1231⟩,⟨Z1940,Z5716,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z7015,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u44 Z575 44),Z3739,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1392,(R (R Z4932 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2076,Z6114,Z2076,Z2076⟩,⟨Z2859,Z7491,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2882,Z7514,(R u1 Z15 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3823,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,Z5023,Z1419,Z1419⟩,⟨Z2182,Z6218,Z2182,Z2182⟩⟩,⟨⟨(R u20 Z151 20),(R u124 Z3093 124),Z7637,(R u20 Z151 20)⟩,⟨(R u20 Z994 20),Z4102,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1606,(R (R Z5240 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6514,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z329,Z3335,Z7848,Z329⟩,⟨Z1170,Z4518,Z1170,Z1170⟩,⟨Z1825,Z5502,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6823,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z492,Z3593,Z492,Z492⟩,⟨Z1304,Z4807,Z1304,Z1304⟩,⟨(R u103 Z2010 103),Z5807,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2778 126),Z7139,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2934 113),Z7533,(R u65 Z32 65)⟩,⟨(R u16 Z788 16),Z3856,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1460 u84 84),(R (R Z5067 u15 15) u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2230,Z6350,Z2230,Z2230⟩⟩,⟨⟨(R Z192 u84 84),(R u126 (R Z3206 u125 125) 126),Z7680,(R Z192 u84 84)⟩,⟨(R u20 Z1011 20),(R (R Z4196 u15 15) u79 79),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1656 u80 80),(R (R Z5262 u15 15) u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2435,Z6578,Z2435,Z2435⟩⟩,⟨⟨(R u16 Z361 16),Z3385,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1195,Z4608,Z1195,Z1195⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6876,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z516,Z3642,Z516,Z516⟩,⟨Z1344,Z4862,Z1344,Z1344⟩,⟨Z2043,Z5994,Z2043,Z2043⟩,⟨Z2822,Z7232,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z2989 126),Z7556,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z3981 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),Z5148,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2255 44),Z6386,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z267,Z3264,Z7723,Z267⟩,⟨Z1111,(R (R Z4234 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1736,(R (R Z5298 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6681,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z386,Z3469,Z386,Z386⟩,⟨(R u20 Z1212 20),(R (R Z4734 u15 15) u79 79),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5667,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u20 Z2647 20),Z6958,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z563 u79 79),Z3696,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1369,Z4914,Z1369,Z1369⟩,⟨(R u103 Z2060 103),Z6058,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2846,Z7316,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3032 124),Z7582,(R u1 Z102 1)⟩,⟨Z936,Z4030,Z936,Z936⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5216 u15 15) u79 79),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2318 109),Z6442,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,(R u126 Z3304 126),Z7786,Z290⟩,⟨Z1137,Z4356,Z1137,Z1137⟩,⟨(R u103 Z1796 103),Z5454,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),Z6798,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3530,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,(R (R Z4770 u15 15) u79 79),Z1241,Z1241⟩,⟨Z1950,Z5734,Z1950,Z1950⟩,⟨Z2734,Z7054,Z2734,Z2734⟩⟩,⟨⟨Z579,Z3765,Z579,Z579⟩,⟨Z1400,Z4957,Z1400,Z1400⟩,⟨(R u109 Z2115 109),Z6130,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2865,Z7496,Z2865,Z2865⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2886,Z7519,(R u65 Z20 65)⟩,⟨Z671,Z3827,Z671,Z671⟩,⟨(R u20 Z1430 20),Z5042,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2186 u108 108),Z6242,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u20 Z161 20),(R u124 (R Z3101 u108 108) 124),Z7643,(R u20 Z161 20)⟩,⟨(R u20 Z998 20),(R (R Z4124 u15 15) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u16 Z1625 16),(R (R Z5246 u15 15) u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2364 109),Z6529,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u103 Z336 103),Z3352,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1175,Z4534,Z1175,Z1175⟩,⟨(R u44 Z1829 44),Z5527,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2553 113),Z6830,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z499,Z3613,Z499,Z499⟩,⟨Z1315,Z4817,Z1315,Z1315⟩,⟨(R u103 Z2020 103),Z5846,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2796,Z7203,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2967 u60 60) u62 62),Z7537,(R u1 Z37 1)⟩,⟨(R u16 Z792 16),Z3868,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1474 29),Z5090,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2236 u108 108),Z6358,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3211,Z7687,(R u1 Z206 1)⟩,⟨(R u29 Z1044 29),(R (R Z4206 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5268 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6606,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z365,Z3413,Z365,Z365⟩,⟨Z1199,Z4656,Z1199,Z1199⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6887,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z536,Z3649,Z536,Z536⟩,⟨Z1349,Z4869,Z1349,Z1349⟩,⟨Z2047,Z6014,Z2047,Z2047⟩,⟨(R u103 Z2829 103),Z7248,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3018,Z7562,(R u65 Z69 65)⟩,⟨Z883,Z3991,Z883,Z883⟩,⟨(R u29 Z1503 29),Z5158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6395,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨Z273,Z3284,Z7731,Z273⟩,⟨Z1118,(R (R Z4250 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1756,(R (R Z5306 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u49 Z2499 49),Z6694,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z395,Z3491,Z395,Z395⟩,⟨Z1216,Z4745,Z1216,Z1216⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5693,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2665 124),Z6991,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z567,Z3726,Z567,Z567⟩,⟨Z1377,(R (R Z4923 u15 15) u79 79),Z1377,Z1377⟩,⟨(R u103 Z2064 103),Z6078,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2850,Z7342,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3037,Z7596,(R u65 Z116 65)⟩,⟨Z980,Z4050,Z980,Z980⟩,⟨(R u29 Z1555 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2324 109),Z6458,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z295,(R u124 Z3308 124),Z7795,Z295⟩,⟨Z1142,Z4402,Z1142,Z1142⟩,⟨Z1800,Z5467,Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z6806,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z462,Z3538,Z462,Z462⟩,⟨(R Z1248 u84 84),(R (R Z4774 u15 15) u79 79),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1963,Z5746,Z1963,Z1963⟩,⟨(R u126 Z2762 126),Z7085,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z3795,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1406,Z4984,Z1406,Z1406⟩,⟨Z2133,Z6154,Z2133,Z2133⟩,⟨Z2869,Z7500,Z2869,Z2869⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2874,Z7506,(R u1 Z4 1)⟩,⟨Z605,Z3814,Z605,Z605⟩,⟨Z1411,Z5006,Z1411,Z1411⟩,⟨(R u44 Z2152 44),Z6186,(R u44 Z2152 44),(R u44 Z2152 44)⟩⟩,⟨⟨(R u65 Z127 65),(R u124 Z3080 124),Z7622,(R u65 Z127 65)⟩,⟨(R Z985 u84 84),Z4078,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1580 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6482,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z300,Z3320,Z7810,Z300⟩,⟨Z1147,Z4470,Z1147,Z1147⟩,⟨Z1818,Z5476,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z6812,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z481,Z3568,Z481,Z481⟩,⟨Z1254,(R (R Z4780 u15 15) u79 79),Z1254,Z1254⟩,⟨Z1972,Z5769,Z1972,Z1972⟩,⟨Z2770,Z7091,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2892,Z7525,(R u65 Z25 65)⟩,⟨Z714,Z3847,Z714,Z714⟩,⟨Z1445,(R (R Z5059 u15 15) u79 79),Z1445,Z1445⟩,⟨(R u44 Z2196 44),Z6258,(R u44 Z2196 44),(R u44 Z2196 44)⟩⟩,⟨⟨Z178,(R u45 (R u29 Z3124 29) 45),Z7652,Z178⟩,⟨(R u20 Z1003 20),Z4148,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1641,(R (R Z5252 u15 15) u79 79),Z1641,Z1641⟩,⟨(R u45 Z2394 45),Z6546,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z354,Z3373,Z354,Z354⟩,⟨Z1183,Z4556,Z1183,Z1183⟩,⟨Z1834,Z5546,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z506,Z3620,Z506,Z506⟩,⟨Z1328,Z4833,Z1328,Z1328⟩,⟨(R u103 Z2026 103),Z5962,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2813 u39 39),Z7209,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z2976 124),Z7543,(R u1 Z42 1)⟩,⟨(R u16 Z797 16),Z3883,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1486 93),Z5097,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,Z6369,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z233 65),Z3237,Z7696,(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R (R Z4215 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5276 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6626,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z370 16),Z3427,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1204,Z4676,Z1204,Z1204⟩,⟨(R Z1865 u108 108),Z5618,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2612 113),Z6948,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,Z3675,Z547,Z547⟩,⟨Z1356,Z4889,Z1356,Z1356⟩,⟨(R Z2053 u39 39),Z6034,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2835,Z7308,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3024 u60 60),Z7570,(R u1 Z89 1)⟩,⟨Z926,Z4006,Z926,Z926⟩,⟨(R u93 Z1528 93),Z5186,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2305 45),Z6410,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z282,(R u124 Z3295 124),Z7743,Z282⟩,⟨Z1124,Z4333,Z1124,Z1124⟩,⟨Z1763,Z5426,Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6753,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3503,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1221,Z4756,Z1221,Z1221⟩,⟨Z1934,Z5710,Z1934,Z1934⟩,⟨Z2681,Z7008,Z2681,Z2681⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z3733,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1388,(R (R Z4928 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2073,Z6098,Z2073,Z2073⟩,⟨Z2856,Z7390,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2879,Z7511,(R u1 Z11 1)⟩,⟨(R Z615 u108 108),Z3820,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u20 Z1415 20),Z5012,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2171,Z6202,Z2171,Z2171⟩⟩,⟨⟨Z139,(R u124 Z3087 124),Z7633,Z139⟩,⟨(R u20 Z991 20),Z4093,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1592 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2357 109),Z6498,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3326,Z7844,(R (R Z324 u15 15) u39 39)⟩,⟨Z1158,Z4492,Z1158,Z1158⟩,⟨Z1822,Z5490,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z6819,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z486,Z3585,Z486,Z486⟩,⟨(R u93 Z1287 93),Z4803,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5782,Z1976,Z1976⟩,⟨(R u126 Z2775 126),Z7127,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2921 113),Z7529,(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z3852,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u124 Z1452 124),(R (R Z5063 u15 15) u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2209,Z6278,Z2209,Z2209⟩⟩,⟨⟨(R Z188 u84 84),(R u126 Z3202 126),Z7666,(R Z188 u84 84)⟩,⟨(R u20 Z1007 20),Z4170,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1653 u80 80),(R (R Z5258 u15 15) u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6562,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u16 Z358 16),Z3380,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1191,Z4593,Z1191,Z1191⟩,⟨(R u44 Z1838 44),Z5568,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2578 49),Z6855,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z510,Z3637,Z510,Z510⟩,⟨Z1335,Z4852,Z1335,Z1335⟩,⟨Z2030,Z5982,Z2030,Z2030⟩,⟨(R u103 Z2819 103),Z7214,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 (R u124 Z2984 124) 126),Z7553,(R u65 Z62 65)⟩,⟨(R u16 Z803 16),Z3902,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1491 93),Z5133,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2247 44),Z6378,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z261,(R Z3260 u125 125),Z7706,Z261⟩,⟨Z1107,(R (R Z4229 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1733,(R (R Z5293 u15 15) u79 79),Z1733,Z1733⟩,⟨(R (R Z2487 u80 80) u108 108),Z6666,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z380,Z3454,Z380,Z380⟩,⟨(R u20 Z1208 20),Z4696,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z1869 u108 108),Z5634,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2616 113),Z6953,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z560 u79 79),Z3691,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1360,Z4906,Z1360,Z1360⟩,⟨(R u103 Z2057 103),Z6047,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2843,Z7312,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3029 124),Z7577,(R u1 Z99 1)⟩,⟨(R Z932 u84 84),Z4024,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),(R (R Z5211 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),Z6430,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z287,(R u126 (R u124 Z3301 124) 126),Z7762,Z287⟩,⟨Z1134,Z4350,Z1134,Z1134⟩,⟨(R Z1788 u39 39),Z5438,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),Z6795,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3515,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1235,Z4763,Z1235,Z1235⟩,⟨Z1943,Z5718,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7029,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3741,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1394,(R (R Z4933 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2082,Z6118,Z2082,Z2082⟩,⟨Z2860,Z7492,Z2860,Z2860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2883,Z7516,(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3824,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u20 Z1424 20),Z5036,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2183 u108 108),Z6222,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨(R u20 Z153 20),(R u124 Z3096 124),Z7640,(R u20 Z153 20)⟩,⟨(R u20 Z995 20),Z4103,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u16 Z1622 16),(R (R Z5241 u15 15) u79 79),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6518,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u103 Z330 103),Z3337,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1171,Z4526,Z1171,Z1171⟩,⟨(R u44 Z1826 44),Z5516,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2550 113),Z6826,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z496,Z3594,Z496,Z496⟩,⟨Z1307,Z4808,Z1307,Z1307⟩,⟨(R u103 Z2011 103),Z5810,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2780 126),Z7165,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2939 113),Z7534,(R u65 Z34 65)⟩,⟨(R u16 Z789 16),Z3857,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1469 29),(R (R Z5068 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2232,Z6353,Z2232,Z2232⟩⟩,⟨⟨(R Z193 u84 84),(R u126 (R Z3207 u125 125) 126),Z7681,(R Z193 u84 84)⟩,⟨(R u20 Z1013 20),(R (R Z4198 u15 15) u79 79),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R Z1657 u80 80),(R (R Z5263 u15 15) u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6582,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R u16 Z362 16),Z3386,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1196,Z4649,Z1196,Z1196⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6877,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z522,Z3644,Z522,Z522⟩,⟨Z1345,Z4863,Z1345,Z1345⟩,⟨Z2044,Z5998,Z2044,Z2044⟩,⟨(R u103 Z2823 103),Z7234,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 Z2990 126),Z7558,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z3982 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5151,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u44 Z2257 44),Z6390,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨Z268,Z3272,Z7725,Z268⟩,⟨Z1114,(R (R Z4236 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1737,(R (R Z5299 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u49 Z2495 49),Z6682,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z389,Z3471,Z389,Z389⟩,⟨(R u20 Z1213 20),Z4738,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z1905 109),Z5668,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),Z6960,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z564 u79 79),Z3708,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1370,Z4915,Z1370,Z1370⟩,⟨(R u103 Z2061 103),Z6062,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2847,Z7317,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3033 124),Z7583,(R u1 Z103 1)⟩,⟨(R u20 Z941 20),Z4032,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5217 u15 15) u79 79),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2319 109),Z6446,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z291,(R u126 Z3305 126),Z7789,Z291⟩,⟨Z1138,Z4378,Z1138,Z1138⟩,⟨(R u103 Z1797 103),Z5457,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3531,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1242,(R (R Z4771 u15 15) u79 79),Z1242,Z1242⟩,⟨Z1956,Z5738,Z1956,Z1956⟩,⟨Z2750,Z7082,Z2750,Z2750⟩⟩,⟨⟨(R u44 Z580 44),Z3767,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1401,Z4960,Z1401,Z1401⟩,⟨(R u109 Z2116 109),Z6134,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2866,Z7497,Z2866,Z2866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2887,Z7520,(R u65 Z21 65)⟩,⟨(R u16 Z682 16),Z3829,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1436 u60 60),Z5043,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2187,Z6243,Z2187,Z2187⟩⟩,⟨⟨Z163,(R u124 (R Z3102 u108 108) 124),Z7644,Z163⟩,⟨(R u20 Z999 20),Z4130,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u16 Z1626 16),(R (R Z5247 u15 15) u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6530,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u103 Z342 103),Z3353,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1179,Z4536,Z1179,Z1179⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6833,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z500,Z3614,Z500,Z500⟩,⟨Z1321,Z4819,Z1321,Z1321⟩,⟨(R u103 Z2021 103),Z5853,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2808 u39 39),Z7204,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z2968 u60 60) u62 62),Z7538,(R u1 Z38 1)⟩,⟨(R u16 Z793 16),Z3875,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1477 29),Z5092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u108 108),Z6362,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3216,Z7688,(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),(R (R Z4210 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5270 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2455 16),Z6610,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z366,Z3417,Z366,Z366⟩,⟨Z1200,Z4658,Z1200,Z1200⟩,⟨Z1856,Z5608,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6903,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z537 u15 15),Z3651,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1350,Z4870,Z1350,Z1350⟩,⟨Z2049,Z6018,Z2049,Z2049⟩,⟨(R u103 Z2830 103),Z7251,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3020 u60 60),Z7563,(R u65 Z70 65)⟩,⟨(R u20 Z894 20),Z3994,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1505 29),Z5160,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6398,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨Z275,(R (R Z3285 u60 60) u62 62),Z7733,Z275⟩,⟨Z1119,(R (R Z4252 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1759,(R (R Z5309 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u49 Z2503 49),Z6702,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z398,Z3495,Z398,Z398⟩,⟨Z1217,Z4746,Z1217,Z1217⟩,⟨Z1924,Z5694,Z1924,Z1924⟩,⟨Z2666,Z6992,Z2666,Z2666⟩⟩,⟨⟨Z568,Z3727,Z568,Z568⟩,⟨Z1380,(R (R Z4924 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u103 Z2065 103),Z6082,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2851,Z7352,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3042,Z7597,(R u65 Z117 65)⟩,⟨Z981,Z4051,Z981,Z981⟩,⟨(R u29 Z1557 29),(R (R Z5223 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2326 109),Z6462,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z296,(R u124 Z3309 124),Z7803,Z296⟩,⟨Z1143,Z4422,Z1143,Z1143⟩,⟨(R u103 Z1808 103),Z5468,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2522,Z6807,Z2522,Z2522⟩⟩,⟨⟨Z466,Z3539,Z466,Z466⟩,⟨(R Z1249 u84 84),(R (R Z4775 u15 15) u79 79),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1966,Z5754,Z1966,Z1966⟩,⟨Z2763,Z7086,Z2763,Z2763⟩⟩,⟨⟨(R u44 Z585 44),Z3797,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1407,Z4995,Z1407,Z1407⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨Z2870,Z7501,Z2870,Z2870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2875,Z7507,(R u1 Z5 1)⟩,⟨(R Z612 u80 80),Z3816,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1412,Z5007,Z1412,Z1412⟩,⟨Z2156,Z6190,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z128 65),(R u124 Z3082 124),Z7625,(R u65 Z128 65)⟩,⟨(R Z986 u84 84),Z4080,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2336 45),Z6486,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z321 u15 15),Z3321,Z7811,(R Z321 u15 15)⟩,⟨Z1148,Z4474,Z1148,Z1148⟩,⟨Z1819,Z5477,Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z6815,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z482,Z3572,Z482,Z482⟩,⟨(R u29 Z1255 29),(R (R Z4783 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z5770,Z1973,Z1973⟩,⟨(R u126 Z2771 126),Z7093,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2893,Z7526,(R u65 Z26 65)⟩,⟨Z715,Z3848,Z715,Z715⟩,⟨(R u124 Z1446 124),(R (R Z5060 u15 15) u79 79),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2197 44),Z6262,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z180,(R u126 Z3195 126),Z7654,Z180⟩,⟨(R u20 Z1004 20),Z4162,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1643,(R (R Z5253 u15 15) u79 79),Z1643,Z1643⟩,⟨(R u109 Z2409 109),Z6550,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3375,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1184,Z4566,Z1184,Z1184⟩,⟨(R u44 Z1835 44),Z5550,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2575,Z6847,Z2575,Z2575⟩⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,⟨Z1329,Z4839,Z1329,Z1329⟩,⟨(R u103 Z2027 103),Z5966,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2816 103),Z7210,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z2978 126),Z7544,(R u1 Z43 1)⟩,⟨(R u16 (R Z798 u15 15) 16),Z3884,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1487 93),Z5120,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2243 44),Z6370,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z244,Z3246,Z7697,Z244⟩,⟨Z1091,(R (R Z4216 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5279 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6654,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u16 Z371 16),Z3430,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1205,Z4680,Z1205,Z1205⟩,⟨(R Z1866 u108 108),Z5620,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2613 113),Z6949,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,Z3677,Z548,Z548⟩,⟨Z1357,Z4890,Z1357,Z1357⟩,⟨(R Z2054 u39 39),Z6038,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2840,Z7309,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3025,Z7572,(R u1 Z90 1)⟩,⟨Z928,Z4008,Z928,Z928⟩,⟨(R u93 Z1529 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2310 45),Z6414,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z284,(R u124 Z3297 124),Z7747,Z284⟩,⟨Z1131,Z4334,Z1131,Z1131⟩,⟨Z1765,Z5433,Z1765,Z1765⟩,⟨(R u113 Z2510 113),Z6765,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3505,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1229,Z4757,Z1229,Z1229⟩,⟨Z1936,Z5712,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z7010,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z573,Z3735,Z573,Z573⟩,⟨Z1389,(R (R Z4930 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2074,Z6102,Z2074,Z2074⟩,⟨Z2857,Z7489,Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2880,Z7512,(R u1 Z12 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z3821,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1416,Z5014,Z1416,Z1416⟩,⟨Z2179,Z6210,Z2179,Z2179⟩⟩,⟨⟨Z141,(R u124 Z3089 124),Z7634,Z141⟩,⟨(R u20 Z992 20),Z4094,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1594 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6502,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3327,Z7846,(R (R Z325 u15 15) u39 39)⟩,⟨Z1167,Z4494,Z1167,Z1167⟩,⟨(R u44 Z1823 44),Z5494,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2531 49),Z6820,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z488,Z3589,Z488,Z488⟩,⟨(R u93 Z1292 93),Z4804,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2004 103),Z5797,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2776,Z7128,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2928 113),Z7530,(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z3854,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1455 124),(R (R Z5064 u15 15) u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2215,Z6282,Z2215,Z2215⟩⟩,⟨⟨(R Z190 u84 84),(R u126 Z3204 126),Z7675,(R Z190 u84 84)⟩,⟨(R u20 Z1008 20),Z4176,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1654,(R (R Z5259 u15 15) u79 79),Z1654,Z1654⟩,⟨(R u109 Z2420 109),Z6566,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z359,Z3382,Z359,Z359⟩,⟨Z1192,Z4596,Z1192,Z1192⟩,⟨Z1841,Z5573,Z1841,Z1841⟩,⟨(R u49 Z2579 49),Z6862,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z511,Z3639,Z511,Z511⟩,⟨Z1341,Z4854,Z1341,Z1341⟩,⟨Z2041,Z5986,Z2041,Z2041⟩,⟨Z2820,Z7215,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 (R u124 Z2985 124) 126),Z7554,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3978,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5138,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2249 44),Z6379,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨Z262,(R Z3261 u125 125),Z7711,Z262⟩,⟨Z1108,(R (R Z4230 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1734,(R (R Z5294 u15 15) u79 79),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6674,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z382,Z3455,Z382,Z382⟩,⟨Z1210,Z4706,Z1210,Z1210⟩,⟨(R Z1870 u108 108),Z5643,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2617 113),Z6954,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z561 u79 79),Z3692,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1363,Z4910,Z1363,Z1363⟩,⟨(R u103 Z2058 103),Z6050,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2844,Z7314,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3030 124),Z7578,(R u1 Z100 1)⟩,⟨(R Z933 u84 84),Z4025,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5212 u15 15) u79 79),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2315 109),Z6434,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z288,(R u126 (R u124 Z3302 124) 126),Z7770,Z288⟩,⟨Z1135,Z4352,Z1135,Z1135⟩,⟨Z1789,Z5445,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6796,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3527,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1236,Z4764,Z1236,Z1236⟩,⟨Z1947,Z5720,Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z7030,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3756,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1395,(R (R Z4936 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z6122,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2862,Z7493,Z2862,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2884,Z7517,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3825,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1425,Z5037,Z1425,Z1425⟩,⟨(R Z2184 u108 108),Z6226,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u20 Z158 20),(R u124 (R Z3099 u108 108) 124),Z7641,(R u20 Z158 20)⟩,⟨(R u20 Z996 20),Z4104,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u16 Z1623 16),(R (R Z5242 u15 15) u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2362 109),Z6522,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z332,Z3339,Z332,Z332⟩,⟨Z1172,Z4528,Z1172,Z1172⟩,⟨(R u44 Z1827 44),Z5521,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2551 113),Z6828,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z497,Z3595,Z497,Z497⟩,⟨Z1309,Z4812,Z1309,Z1309⟩,⟨(R u103 Z2013 103),Z5838,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2783,Z7174,Z2783,Z2783⟩⟩⟩,⟨⟨⟨Z35,(R Z2942 u125 125),Z7535,Z35⟩,⟨(R u16 Z790 16),Z3861,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1470 29),(R (R Z5069 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2233,Z6354,Z2233,Z2233⟩⟩,⟨⟨Z194,(R u126 (R Z3208 u125 125) 126),Z7684,Z194⟩,⟨(R u20 Z1014 20),(R (R Z4200 u15 15) u79 79),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1658 u80 80),(R (R Z5264 u15 15) u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u44 Z2452 44),Z6586,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z363,Z3390,Z363,Z363⟩,⟨Z1197,Z4652,Z1197,Z1197⟩,⟨Z1850,Z5598,Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6880,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z533 u15 15),Z3645,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1347,Z4864,Z1347,Z1347⟩,⟨Z2045,Z6006,Z2045,Z2045⟩,⟨(R u103 Z2827 103),Z7237,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u126 Z2991 126),Z7559,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z3983 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z5152,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2260 44),Z6393,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z269,Z3273,Z7726,Z269⟩,⟨Z1116,(R (R Z4238 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1751,(R (R Z5302 u15 15) u79 79),Z1751,Z1751⟩,⟨(R u49 Z2496 49),Z6683,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z391,Z3472,Z391,Z391⟩,⟨(R u20 Z1214 20),Z4740,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z1906 109),Z5671,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2659 124),Z6971,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z565,Z3719,Z565,Z565⟩,⟨Z1374,Z4916,Z1374,Z1374⟩,⟨(R u103 Z2062 103),Z6066,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2848,Z7318,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3034 124),Z7587,(R u1 Z104 1)⟩,⟨Z962,Z4036,Z962,Z962⟩,⟨Z1553,(R (R Z5218 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u109 Z2321 109),Z6450,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z293,(R u126 Z3306 126),Z7790,Z293⟩,⟨Z1140,Z4382,Z1140,Z1140⟩,⟨(R u103 Z1798 103),Z5459,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2518 113),Z6803,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3533,Z455,Z455⟩,⟨Z1243,(R (R Z4772 u15 15) u79 79),Z1243,Z1243⟩,⟨Z1957,Z5739,Z1957,Z1957⟩,⟨Z2757,Z7083,Z2757,Z2757⟩⟩,⟨⟨(R u44 Z581 44),Z3793,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1403,Z4962,Z1403,Z1403⟩,⟨(R u109 Z2121 109),Z6146,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z7498,Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2889,Z7521,(R u65 Z22 65)⟩,⟨(R u16 Z683 16),Z3830,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1440,Z5047,Z1440,Z1440⟩,⟨(R Z2188 u108 108),Z6246,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z172,(R u124 (R Z3103 u108 108) 124),Z7646,Z172⟩,⟨(R u20 Z1000 20),Z4132,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1628,(R (R Z5248 u15 15) u79 79),Z1628,Z1628⟩,⟨Z2382,Z6531,Z2382,Z2382⟩⟩,⟨⟨(R u103 Z345 103),Z3355,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1180,Z4538,Z1180,Z1180⟩,⟨Z1831,Z5533,Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6838,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z501,Z3615,Z501,Z501⟩,⟨Z1322,Z4821,Z1322,Z1322⟩,⟨(R u103 Z2022 103),Z5856,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2809,Z7205,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2970 u60 60),Z7540,(R u1 Z39 1)⟩,⟨(R u16 Z794 16),Z3880,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1483 29),Z5093,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2238 u108 108),Z6365,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3233,Z7689,(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R (R Z4212 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5271 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2469,Z6614,Z2469,Z2469⟩⟩,⟨⟨(R u16 Z367 16),Z3420,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1201,Z4660,Z1201,Z1201⟩,⟨Z1857,Z5610,Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6918,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,Z3660,Z541,Z541⟩,⟨Z1353,Z4871,Z1353,Z1353⟩,⟨Z2050,Z6022,Z2050,Z2050⟩,⟨Z2831,Z7259,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3021 u60 60),Z7565,(R u65 Z71 65)⟩,⟨(R u20 Z897 20),Z3996,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u29 Z1506 29),Z5172,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6402,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨Z276,(R u126 (R u124 Z3291 124) 126),Z7735,Z276⟩,⟨Z1120,Z4314,Z1120,Z1120⟩,⟨Z1760,Z5420,Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6717,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3496,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u20 Z1218 20),(R (R Z4751 u15 15) u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1925,Z5697,Z1925,Z1925⟩,⟨(R u124 Z2668 124),Z6995,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u44 Z569 44),Z3729,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1381,(R (R Z4925 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u103 Z2066 103),Z6086,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2852,Z7353,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3044,Z7599,(R u65 Z118 65)⟩,⟨Z982,(R (R Z4054 u15 15) u79 79),Z982,Z982⟩,⟨(R u29 Z1564 29),(R (R Z5224 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6470,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z297,Z3317,Z7804,Z297⟩,⟨Z1144,Z4426,Z1144,Z1144⟩,⟨(R u103 Z1809 103),Z5469,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2523 49),Z6808,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3540,Z471,Z471⟩,⟨(R Z1250 u84 84),(R (R Z4777 u15 15) u79 79),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1967,Z5756,Z1967,Z1967⟩,⟨Z2764,Z7087,Z2764,Z2764⟩⟩,⟨⟨Z593,Z3799,Z593,Z593⟩,⟨Z1408,Z4996,Z1408,Z1408⟩,⟨(R u44 Z2138 44),Z6170,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2871,Z7502,Z2871,Z2871⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2877,Z7509,(R u1 Z8 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z3817,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1413,Z5008,Z1413,Z1413⟩,⟨Z2161,Z6194,Z2161,Z2161⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z3083 124),Z7629,(R u65 Z129 65)⟩,⟨Z988,Z4082,Z988,Z988⟩,⟨(R u93 Z1583 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2338 45),Z6490,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3323,Z7816,(R (R Z322 u15 15) u39 39)⟩,⟨Z1154,Z4475,Z1154,Z1154⟩,⟨(R u44 Z1820 44),Z5488,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2528 49),Z6817,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z483,Z3574,Z483,Z483⟩,⟨(R u93 Z1281 93),Z4799,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5774,Z1974,Z1974⟩,⟨Z2772,Z7094,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u49 Z2895 49),Z7527,(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z3849,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5061 u15 15) u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u44 Z2198 44),Z6270,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z182,(R u126 Z3197 126),Z7659,Z182⟩,⟨(R u20 Z1005 20),Z4164,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1647,(R (R Z5254 u15 15) u79 79),Z1647,Z1647⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6554,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z356,Z3376,Z356,Z356⟩,⟨Z1186,Z4568,Z1186,Z1186⟩,⟨(R u44 Z1836 44),Z5552,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2576 49),Z6848,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z508,Z3633,Z508,Z508⟩,⟨Z1330,Z4840,Z1330,Z1330⟩,⟨(R u103 Z2028 103),Z5974,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2817,Z7212,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z2979 126),Z7545,(R u1 Z44 1)⟩,⟨(R u16 (R Z799 u15 15) 16),Z3886,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u93 Z1489 93),Z5122,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2244 44),Z6371,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z247,(R Z3258 u125 125),Z7699,Z247⟩,⟨Z1095,(R (R Z4220 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1712,(R (R Z5280 u15 15) u79 79),Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6658,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z372,Z3451,Z372,Z372⟩,⟨(R u20 Z1206 20),Z4692,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1867,Z5632,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6950,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z558,Z3689,Z558,Z558⟩,⟨Z1358,Z4893,Z1358,Z1358⟩,⟨(R Z2055 u39 39),Z6045,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2841,Z7310,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3026 124),Z7574,(R u1 Z91 1)⟩,⟨(R Z930 u84 84),Z4009,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5209 u15 15) u79 79),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2312 45),Z6418,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z285,Z3299,Z7758,Z285⟩,⟨Z1132,Z4336,Z1132,Z1132⟩,⟨(R Z1786 u39 39),Z5436,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),Z6793,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3506,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1230,Z4759,Z1230,Z1230⟩,⟨Z1937,Z5713,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z7011,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u44 Z574 44),Z3737,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1391,(R (R Z4931 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2075,Z6106,Z2075,Z2075⟩,⟨Z2858,Z7490,Z2858,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2881,Z7513,(R u1 Z13 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z3822,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u20 Z1418 20),Z5015,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2180,Z6214,Z2180,Z2180⟩⟩,⟨⟨(R u20 Z147 20),(R u124 Z3091 124),Z7635,(R u20 Z147 20)⟩,⟨(R u20 Z993 20),Z4096,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1604 u79 79),(R (R Z5238 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2359 109),Z6510,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3328,Z7847,(R (R Z326 u15 15) u39 39)⟩,⟨Z1169,Z4514,Z1169,Z1169⟩,⟨Z1824,Z5499,Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z6821,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z489,Z3591,Z489,Z489⟩,⟨(R u93 Z1293 93),Z4806,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2009 103),Z5798,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u126 Z2777 126),Z7131,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2933 113),Z7531,(R u65 Z31 65)⟩,⟨Z722,Z3855,Z722,Z722⟩,⟨(R u124 Z1458 124),(R (R Z5066 u15 15) u79 79),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2229,Z6286,Z2229,Z2229⟩⟩,⟨⟨(R Z191 u84 84),(R u126 (R Z3205 u125 125) 126),Z7677,(R Z191 u84 84)⟩,⟨(R u20 Z1009 20),(R (R Z4194 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1655 u80 80),(R (R Z5261 u15 15) u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6570,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z360,Z3384,Z360,Z360⟩,⟨Z1193,Z4604,Z1193,Z1193⟩,⟨Z1845,Z5580,Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z6873,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨Z1343,Z4861,Z1343,Z1343⟩,⟨Z2042,Z5990,Z2042,Z2042⟩,⟨(R u103 Z2821 103),Z7227,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z2988 124),Z7555,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z5143,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2253 44),Z6382,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z263,(R Z3263 u125 125),Z7722,Z263⟩,⟨Z1109,(R (R Z4232 u15 15) u79 79),Z1109,Z1109⟩,⟨Z1735,(R (R Z5297 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u49 Z2491 49),Z6678,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z385,Z3456,Z385,Z385⟩,⟨Z1211,Z4733,Z1211,Z1211⟩,⟨(R Z1894 u39 39),Z5658,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2628,Z6955,Z2628,Z2628⟩⟩,⟨⟨Z562,Z3694,Z562,Z562⟩,⟨Z1368,Z4911,Z1368,Z1368⟩,⟨(R u103 Z2059 103),Z6054,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2845,Z7315,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3031 124),Z7580,(R u1 Z101 1)⟩,⟨Z934,Z4028,Z934,Z934⟩,⟨(R u93 Z1534 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),Z6438,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z289,(R u126 (R u124 Z3303 124) 126),Z7775,Z289⟩,⟨Z1136,Z4354,Z1136,Z1136⟩,⟨(R Z1791 u39 39),Z5449,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),Z6797,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3528,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1237,(R (R Z4769 u15 15) u79 79),Z1237,Z1237⟩,⟨Z1948,Z5733,Z1948,Z1948⟩,⟨(R Z2731 u125 125),Z7039,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z3763,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨Z1396,Z4955,Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z6126,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2864,Z7495,Z2864,Z2864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2885,Z7518,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3826,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1427 20),Z5038,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2185 u108 108),Z6238,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u20 Z160 20),(R u124 Z3100 124),Z7642,(R u20 Z160 20)⟩,⟨(R u20 Z997 20),(R (R Z4122 u15 15) u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1624,(R (R Z5243 u15 15) u79 79),Z1624,Z1624⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6526,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u103 Z333 103),Z3351,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1173,Z4532,Z1173,Z1173⟩,⟨Z1828,Z5526,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6829,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z498,Z3596,Z498,Z498⟩,⟨Z1310,Z4815,Z1310,Z1310⟩,⟨(R u103 Z2016 103),Z5843,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2787,Z7202,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2946,Z7536,(R u1 Z36 1)⟩,⟨(R u16 Z791 16),Z3866,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1473 29),(R (R Z5072 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2235,Z6355,Z2235,Z2235⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R Z3209 u125 125) 126),Z7686,(R u1 Z195 1)⟩,⟨Z1042,(R (R Z4202 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1659,(R (R Z5267 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6590,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u16 Z364 16),Z3412,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1198,Z4654,Z1198,Z1198⟩,⟨Z1851,Z5601,Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6882,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z534 u15 15),Z3647,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1348,Z4867,Z1348,Z1348⟩,⟨Z2046,Z6010,Z2046,Z2046⟩,⟨Z2828,Z7247,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2999,Z7560,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z3984 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z5153,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6394,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩⟩,⟨⟨Z270,Z3274,Z7729,Z270⟩,⟨Z1117,(R (R Z4240 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1752,(R (R Z5303 u15 15) u79 79),Z1752,Z1752⟩,⟨(R u49 Z2498 49),Z6690,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z392,Z3488,Z392,Z392⟩,⟨Z1215,Z4741,Z1215,Z1215⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5675,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2662 124),Z6988,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z566 16),Z3725,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1375,(R (R Z4922 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u103 Z2063 103),Z6070,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2849,Z7319,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3035 124),Z7588,(R u65 Z115 65)⟩,⟨Z979,Z4046,Z979,Z979⟩,⟨(R u29 Z1554 29),(R (R Z5221 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z294,(R u124 Z3307 124),Z7793,Z294⟩,⟨Z1141,Z4396,Z1141,Z1141⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨(R u113 Z2519 113),Z6805,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3536,Z459,Z459⟩,⟨Z1247,(R (R Z4773 u15 15) u79 79),Z1247,Z1247⟩,⟨Z1962,Z5743,Z1962,Z1962⟩,⟨(R Z2759 u62 62),Z7084,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z3794,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1404,Z4981,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6150,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z7499,Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2890,Z7522,(R u65 Z23 65)⟩,⟨(R u16 Z684 16),Z3842,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1442,Z5053,Z1442,Z1442⟩,⟨Z2189,Z6250,Z2189,Z2189⟩⟩,⟨⟨Z174,(R u124 (R Z3104 u108 108) 124),Z7647,Z174⟩,⟨(R u20 Z1001 20),Z4136,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1637,(R (R Z5249 u15 15) u79 79),Z1637,Z1637⟩,⟨(R u45 Z2383 45),Z6534,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z347 u79 79),Z3359,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1181,Z4553,Z1181,Z1181⟩,⟨(R u44 Z1832 44),Z5537,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2556 113),Z6839,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z3617,Z503,Z503⟩,⟨Z1323,Z4822,Z1323,Z1323⟩,⟨(R u103 Z2024 103),Z5954,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2810 u39 39),Z7206,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 (R u124 Z2973 124) 126),Z7541,(R u1 Z40 1)⟩,⟨(R u16 Z795 16),Z3881,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1484 93),Z5095,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2239 u108 108),Z6366,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3234,Z7691,(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),(R (R Z4213 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5272 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,Z6618,Z2475,Z2475⟩⟩,⟨⟨(R u16 Z368 16),Z3422,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u20 Z1202 20),Z4672,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1860,Z5612,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6946,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,Z3661,Z542,Z542⟩,⟨Z1354,Z4872,Z1354,Z1354⟩,⟨(R Z2051 u39 39),Z6026,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),Z7285,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨Z87,(R Z3022 u60 60),Z7567,Z87⟩,⟨(R u20 Z898 20),Z3998,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 Z1508 29),Z5173,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2299 45),Z6403,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z277,(R u126 Z3292 126),Z7740,Z277⟩,⟨Z1121,Z4316,Z1121,Z1121⟩,⟨Z1761,Z5422,Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6730,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3498,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1219 20),Z4753,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,⟨(R u124 Z2671 124),Z6996,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3730,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1382,(R (R Z4926 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2069,Z6090,Z2069,Z2069⟩,⟨Z2854,Z7356,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3051,Z7604,(R u65 Z125 65)⟩,⟨(R Z983 u84 84),(R (R Z4056 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z6474,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z298,Z3318,Z7807,Z298⟩,⟨Z1145,Z4448,Z1145,Z1145⟩,⟨(R u103 Z1810 103),Z5474,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2524 49),Z6809,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,Z3564,Z475,Z475⟩,⟨(R Z1252 u84 84),(R (R Z4778 u15 15) u79 79),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1969,Z5757,Z1969,Z1969⟩,⟨(R u126 Z2768 126),Z7089,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z594,Z3810,Z594,Z594⟩,⟨Z1409,Z5003,Z1409,Z1409⟩,⟨(R u44 Z2150 44),Z6178,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2872,Z7503,Z2872,Z2872⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39463 ok39463)
