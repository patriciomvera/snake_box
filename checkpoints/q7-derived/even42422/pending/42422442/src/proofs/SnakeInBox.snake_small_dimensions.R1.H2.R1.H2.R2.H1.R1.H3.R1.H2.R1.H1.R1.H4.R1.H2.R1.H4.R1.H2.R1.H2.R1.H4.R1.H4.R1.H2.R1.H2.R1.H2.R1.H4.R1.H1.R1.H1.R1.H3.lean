import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s40164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926084202601) (lf 792724803412082702) (lf 57349)) (node (lf 13745439023113) (lf 3539297) (lf 9445831952908610863174) (lf 13745439023113)) (node (lf 31339772796951) (lf 11275468816) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916691) (lf 6715425586424339398702) (lf 14295916691) (lf 14295916691))) (node (node (lf 13355835527) (lf 16577880247) (lf 1044931880640380950) (lf 13355835527)) (node (lf 352291) (lf 783709902542848024) (lf 352291) (lf 352291)) (node (lf 1548459) (lf 7379508360984463310872) (lf 1548459) (lf 1548459)) (node (lf 53332287234073) (lf 117660629778496) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 6346382602072256233604) (lf 3350935) (lf 129755660517446) (lf 6346382602072256233604)) (node (lf 8560081976655523119240) (lf 94569275613228) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 7822239228152575868956) (lf 1728707) (lf 1728707)) (node (lf 140752589668560) (lf 1153011674963247140) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 29139004497941) (lf 3408175) (lf 7969885242734605287460) (lf 29139004497941)) (node (lf 97318524526761) (lf 1080969474624847936) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107668906181) (lf 963865989043896366) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 6051171644292049518604) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 1138823) (lf 132507057856689) (lf 129752305074196) (lf 1138823)) (node (lf 101715094462613) (lf 3244399) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 98965710602256) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307530437) (lf 8265096203806836424750) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 110510650499207) (lf 17248985321) (lf 127554355527716) (lf 110510650499207)) (node (lf 125906229469349) (lf 10939990040) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559221) (lf 7896107267041817853976) (lf 12953559221) (lf 12953559221)) (node (lf 119311307448473) (lf 131956428636256) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 10671497359) (lf 3211535) (lf 129757942218856) (lf 10671497359)) (node (lf 33538124849165) (lf 783720904101576748) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027664485213765386246) (lf 116558702215196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876131) (lf 7305577260705321746440) (lf 1876131) (lf 1876131))) (node (node (lf 99516071190661) (lf 3506491) (lf 828759099599945766) (lf 99516071190661)) (node (lf 132503030800529) (lf 963886881576763476) (lf 132503030800529) (lf 132503030800529)) (node (lf 15906513037) (lf 954868685393788992) (lf 15906513037) (lf 15906513037)) (node (lf 15638241481) (lf 135249326424076) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 2483134469) (lf 16443662515) (lf 9445615752638705991700) (lf 2483134469)) (node (lf 237595) (lf 3219847) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 123154966773776) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426915254343) (lf 8855337974269622157364) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 7379454317793297612932) (lf 1007731) (lf 12349472824) (lf 7379454317793297612932)) (node (lf 100616656707719) (lf 954870333855924252) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 7895918118056491204636) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 1153006726691160084) (lf 1728667) (lf 1728667))) (node (node (lf 1225023080250851340) (lf 3424537) (lf 7305658340891777351716) (lf 1225023080250851340)) (node (lf 130304007577741) (lf 1080959579020197934) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259987013) (lf 7084333437505344225310) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 135249057988616) (lf 7852630117) (lf 7852630117))) (node (node (lf 47830433718291) (lf 3211591) (lf 972886382975057990) (lf 47830433718291)) (node (lf 8929043885775664726162) (lf 15033172003) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122059750949006) (lf 15033761888) (lf 122059750949006) (lf 122059750949006)) (node (lf 1639370194860933164) (lf 9445624755439914237964) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 1006706695) (lf 2007269) (lf 140747555733526) (lf 1006706695)) (node (lf 846763051944411276) (lf 954870333050617872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526425) (lf 864783497632940056) (lf 12953526425) (lf 12953526425)) (node (lf 135804116066455) (lf 8265096208204882935862) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 9887580933094851559428) (lf 17248952545) (lf 129754720993336) (lf 9887580933094851559428)) (node (lf 128104984289447) (lf 819744752982736926) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197744817) (lf 8264916049926136627228) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010313305) (lf 13959913552) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 936845489248239752) (lf 3195173) (lf 7305739405685070168100) (lf 936845489248239752)) (node (lf 131403519221931) (lf 864791194952532022) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729796874249) (lf 105563719991326) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 9445615746041636225032) (lf 1892455) (lf 1892455))) (node (node (lf 118207768879239) (lf 3359063) (lf 8560181070686570725444) (lf 118207768879239)) (node (lf 103916265447589) (lf 6346382602065745772560) (lf 103916265447589) (lf 103916265447589)) (node (lf 1712273) (lf 8264961094718503436332) (lf 1712273) (lf 1712273)) (node (lf 62129856929839) (lf 127552879132686) (lf 62129856929839) (lf 62129856929839))))) (node (node (node (node (lf 90119) (lf 70926084153425) (lf 9445624756539425865742) (lf 90119)) (node (lf 48929945346057) (lf 3178857) (lf 9445831958406169002064) (lf 48929945346057)) (node (lf 65424767508503) (lf 7379472327789397770256) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 7084369475098456277038) (lf 1744981) (lf 1744981))) (node (node (lf 7305658333200028598407) (lf 135805189939383) (lf 8560172038198548529174) (lf 7305658333200028598407)) (node (lf 1466531) (lf 878307490654584856) (lf 1466531) (lf 1466531)) (node (lf 1564827) (lf 98966247473176) (lf 1564827) (lf 1564827)) (node (lf 12691792317210304249880) (lf 8265105225299742343240) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 25839664226311) (lf 3547567) (lf 140750776959046) (lf 25839664226311)) (node (lf 1400875) (lf 100066833752118) (lf 1400875) (lf 1400875)) (node (lf 11953940559313576148996) (lf 7379562406379015110684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942181) (lf 891820488761327684) (lf 942181) (lf 942181))) (node (node (lf 46731190509573) (lf 3424565) (lf 9076689887159191650340) (lf 46731190509573)) (node (lf 106114751783081) (lf 13087801408) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311039013001) (lf 864790095776448564) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 6051207673089068548108) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 1204363) (lf 141303419314353) (lf 140747421515796) (lf 1204363)) (node (lf 119309428007063) (lf 3482023) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 8855256889685120040976) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319253) (lf 123156980039726) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 84122371432581) (lf 16443580601) (lf 135250937036836) (lf 84122371432581)) (node (lf 8412526040113757855906) (lf 711654507528044572) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058221) (lf 116558433779736) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 891797947497889800) (lf 14564270233) (lf 14564270233))) (node (node (lf 11745222795) (lf 3457297) (lf 130857722298476) (lf 11745222795)) (node (lf 11068532865973856059428) (lf 864785697394393132) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430052551) (lf 123155772080156) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 82472499068936) (lf 1892515) (lf 1892515))) (node (node (lf 117108525670533) (lf 3440961) (lf 9445615762534310641702) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 1080980471888609364) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15839395980) (lf 954873083440300104) (lf 15839395980) (lf 15839395980)) (node (lf 132506789159081) (lf 7231862344203410636812) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 4630814725) (lf 2007157) (lf 9445831925420820168724) (lf 4630814725)) (node (lf 1302683) (lf 98966985793588) (lf 1302683) (lf 1302683)) (node (lf 106115288719513) (lf 6346382606463792283672) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151174) (lf 116560312827956) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1006739467) (lf 16443613373) (lf 14496956504) (lf 1006739467)) (node (lf 127005875364007) (lf 1008895937198424092) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 864783497901375516) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 11141341222) (lf 6241820701) (lf 6241820701))) (node (node (lf 97316511015053) (lf 3391773) (lf 9002758795676143108132) (lf 97316511015053)) (node (lf 8707709976289488486540) (lf 819754099167117364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453641) (lf 7822230222052832739358) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9445471630853560107016) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238650327059) (lf 3342663) (lf 1044953872617767000) (lf 30238650327059)) (node (lf 29140480991253) (lf 16107462768) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 7084333445201925619756) (lf 1712209) (lf 1712209)) (node (lf 1941739) (lf 792714907807285262) (lf 1941739) (lf 1941739)))) (node (node (node (lf 1543626759) (lf 16443416757) (lf 7231862349700968775702) (lf 1543626759)) (node (lf 10551960982613777399830) (lf 1080971122617221136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499763) (lf 1008898685709058072) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 117659958689846) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9731940491) (lf 17248952513) (lf 140749837434936) (lf 9731940491)) (node (lf 101716705222821) (lf 900806791724818462) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933595545776) (lf 7084333436405832597532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 15972810779) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 82814444134824463330082835) (lf 3326245) (lf 8781478931584518651940) (lf 82814444134824463330082835)) (node (lf 105015240155279) (lf 954870335600754742) (lf 105015240155279) (lf 105015240155279)) (node (lf 119310502125765) (lf 8855392005370522796062) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 9002902895471056437256) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782145171) (lf 3277145) (lf 9445669822222513602628) (lf 118209782145171)) (node (lf 134702591025301) (lf 7379400270195359711248) (lf 134702591025301) (lf 134702591025301)) (node (lf 16175079633) (lf 7896071249239915102252) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 140747018862606) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 286739) (lf 13577380161132188991568) (lf 91269397528596) (lf 286739)) (node (lf 48932092846101) (lf 3309929) (lf 48932092846101) (lf 48932092846101)) (node (lf 93694038668630720082395158) (lf 7084333429808762830864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 7822284274044454305838) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 40133852274697) (lf 16577896665) (lf 9445705825730765193238) (lf 40133852274697)) (node (lf 10773132750418740527108) (lf 954846689523949592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 855787295240175770) (lf 8264961083723387158552) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441764505) (lf 131954818023496) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9961448974183116652550) (lf 3260681) (lf 130855843250256) (lf 9961448974183116652550)) (node (lf 11611234443) (lf 109962437656643) (lf 11611234443) (lf 11611234443)) (node (lf 15369576645) (lf 105563585773596) (lf 15369576645) (lf 15369576645)) (node (lf 843843) (lf 1153040262265569368) (lf 843843) (lf 843843))) (node (node (lf 99516071190675) (lf 3178809) (lf 8781623046772594769956) (lf 99516071190675)) (node (lf 132504104607919) (lf 963880277192015939) (lf 132504104607919) (lf 132504104607919)) (node (lf 7969930299079227113608) (lf 1080962877890625588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551800420) (lf 11812306956) (lf 1621357445551800420) (lf 1621357445551800420)))) (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 7231862348601457147924) (lf 1597587)) (node (lf 119309428007049) (lf 3309941) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558581) (lf 105562780467216) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 8855256909476329340980) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 110512261111941) (lf 17248755897) (lf 107763280150566) (lf 110512261111941)) (node (lf 1368103) (lf 810737553593761820) (lf 1368103) (lf 1368103)) (node (lf 1548461) (lf 123155503644696) (lf 1548461) (lf 1548461)) (node (lf 1007709) (lf 738675560435449868) (lf 1007709) (lf 1007709))) (node (node (lf 11745353871) (lf 3195157) (lf 135255903092846) (lf 11745353871)) (node (lf 97318390292645) (lf 11543273516) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497927) (lf 963862689837924382) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 11812274184) (lf 1990851) (lf 1990851))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 882806693846089784) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 14228676692) (lf 3691421747) (lf 3691421747)) (node (lf 14027382927) (lf 13423149128) (lf 14027382927) (lf 14027382927)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 13221568645) (lf 1675403390463148084) (lf 101165136543766) (lf 13221568645)) (node (lf 10478020865789331144716) (lf 711647910458277904) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639129) (lf 85772107743256) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 123157382692916) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 11476787339) (lf 17181802684) (lf 16376004724) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 10469531676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 1008898685977493532) (lf 1581121) (lf 1581121)) (node (lf 6376054815) (lf 12348489755) (lf 6376054815) (lf 6376054815))) (node (node (lf 97316510998665) (lf 3522845) (lf 891809494249029668) (lf 97316510998665)) (node (lf 25841409253391) (lf 954862087988478004) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852101) (lf 7379517371482252951582) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241477) (lf 891809492369981448) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517546404981246148614) (lf 3293515) (lf 1153056756349272182) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 756688309945827344) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192721) (lf 6715425585324827770924) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823917) (lf 90169483231246) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 4764917767) (lf 2023543) (lf 8707601875600417259542) (lf 4764917767)) (node (lf 855771350710796430) (lf 734172511369134104) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516147) (lf 7379472332187444281368) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 7896107289032050409536) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 95117487743109) (lf 3195139) (lf 127556503011396) (lf 95117487743109)) (node (lf 128105521160357) (lf 954849988058832926) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620096901296) (lf 95667980976156) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12987084341976316444752) (lf 16509747227) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 12013723795) (lf 3260711) (lf 7305793448880598712356) (lf 12013723795)) (node (lf 131403384971407) (lf 12215148598) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035271) (lf 117658348077086) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 8560226073697495678984) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145159) (lf 3539291) (lf 9445831951809099235396) (lf 118209782145159)) (node (lf 6936804533563976614036) (lf 6346391609265000529936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16174948553) (lf 109962706092076) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 7231862345302922264590) (lf 16175194287) (lf 16175194287))))) (node (node (node (node (lf 1138821) (lf 132507192074449) (lf 108861583835156) (lf 1138821)) (node (lf 10330573028832560988180) (lf 3244397) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091751) (lf 7084360451406527102992) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 7822320302841473335342) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 9740205143286557491204) (lf 17249001657) (lf 107763145932836) (lf 9740205143286557491204)) (node (lf 88255274414894044026257412) (lf 1008913529116033048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 7896071238244798824472) (lf 4362575901) (lf 4362575901)) (node (lf 119311441666201) (lf 123159530176596) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 96216999387275) (lf 3195149) (lf 127557845188696) (lf 96216999387275)) (node (lf 8633859947400709554314) (lf 131952670957680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295801989) (lf 109961632350236) (lf 14295801989) (lf 14295801989)) (node (lf 106994141370981130044981282) (lf 81372987424776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117110136283283) (lf 3359035) (lf 9076843009546522525732) (lf 117110136283283)) (node (lf 132503030833321) (lf 13422362691) (lf 132503030833321) (lf 132503030833321)) (node (lf 8560262142083443753096) (lf 963870387090407478) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551784008) (lf 118756651761676) (lf 1621357445551784008) (lf 1621357445551784008)))) (node (node (node (lf 1409359877) (lf 7986913395) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 7969822186296669536392) (lf 3277175) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1405154423445291032) (lf 109960827043856) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1098995421161226388) (lf 8855301945472603127860) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 110512261243017) (lf 1153056760913395896) (lf 127554489745446) (lf 110512261243017)) (node (lf 10847144912192639614982) (lf 900809546141335580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592303) (lf 6641539521041959993372) (lf 4362592303) (lf 4362592303)) (node (lf 778267) (lf 10403037198) (lf 778267) (lf 778267))) (node (node (lf 44531361898509) (lf 3211543) (lf 140753998184566) (lf 44531361898509)) (node (lf 97318390243469) (lf 900815593925050414) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 7084324430306089467934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 114358336749576) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230220957885309060) (lf 3260741) (lf 1107986675215024184) (lf 7822230220957885309060)) (node (lf 12148170899) (lf 1080981571400237142) (lf 12148170899) (lf 12148170899)) (node (lf 16040845511) (lf 14228455508) (lf 16040845511) (lf 16040845511)) (node (lf 1941613) (lf 9445471633052583362572) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11074183301) (lf 2007283) (lf 127553416003606) (lf 11074183301)) (node (lf 103914386137229) (lf 864770297789153296) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622761) (lf 8264852997332330070040) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 8855301946572114755638) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 24740152582155) (lf 211114890494048) (lf 108863999754296) (lf 24740152582155)) (node (lf 92919941079177) (lf 774708756708950046) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441222253865320508) (lf 6641602571436743295004) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1827031) (lf 13154607172) (lf 1827031) (lf 1827031))) (node (node (lf 936828446616682632) (lf 3473695) (lf 1098975077108449316) (lf 936828446616682632)) (node (lf 11142328850567594852390) (lf 1080962874132160564) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933166948361) (lf 7822284265248361283614) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301511) (lf 3293521) (lf 9445705844422462865464) (lf 87421443301511)) (node (lf 93091568025198314593337364) (lf 7895891089861657165840) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078722576) (lf 8855247897879028072492) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941733) (lf 107761669537806) (lf 1941733) (lf 1941733)))) (node (node (node (lf 11208302727) (lf 1684411689229664310) (lf 9445471638550141501462) (lf 11208302727)) (node (lf 8191210140077751713934) (lf 711652308504789016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 417835) (lf 7379481339386699038744) (lf 417835) (lf 417835)) (node (lf 48934106505241) (lf 8265096213702441074752) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 95118293049477) (lf 3285391) (lf 140750642741316) (lf 95118293049477)) (node (lf 128104984289417) (lf 1080950779504255006) (lf 128104984289417) (lf 128104984289417)) (node (lf 614467) (lf 8264952078723155656732) (lf 614467) (lf 614467)) (node (lf 141302345441489) (lf 17181139072) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1220629) (lf 3391789) (lf 8781532974780047196196) (lf 1220629)) (node (lf 8781442908838841073806) (lf 954868679756505152) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147913) (lf 1008900885806055468) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 9445777875628221857800) (lf 16577798375) (lf 16577798375))) (node (node (lf 7896026202252887867526) (lf 3440993) (lf 8560262136579375169606) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 7822131135164449013776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 117659287601196) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 8781388847497343172622) (lf 1974385) (lf 1974385)))))) (node (node (node (node (node (lf 90117) (lf 62129856913489) (lf 828759097989333006) (lf 90117)) (node (lf 31337759301653) (lf 3162467) (lf 8560262142076933308496) (lf 31337759301653)) (node (lf 34638441930791) (lf 6641602564839673528336) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309215443) (lf 7822230230848925761582) (lf 16309215443) (lf 16309215443))) (node (node (lf 11208417415) (lf 16577781975) (lf 1098975076168925206) (lf 11208417415)) (node (lf 1351843) (lf 810737553325326360) (lf 1351843) (lf 1351843)) (node (lf 1548443) (lf 7822230218754297856024) (lf 1548443) (lf 1548443)) (node (lf 12691792317210438565960) (lf 123158187999296) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1171471) (lf 3449251) (lf 130855172161606) (lf 1171471)) (node (lf 8560118005452542083208) (lf 95668787241006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 7896026204447548293148) (lf 1613893) (lf 1613893)) (node (lf 140752589619408) (lf 1153012774474874918) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 46731190542357) (lf 3457327) (lf 8560181053094384680996) (lf 46731190542357)) (node (lf 106114751783085) (lf 1080969471201927232) (lf 106114751783085) (lf 106114751783085)) (node (lf 119310502109321) (lf 1008901985317683246) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1204359) (lf 141303419347121) (lf 130851816718356) (lf 1204359)) (node (lf 119307280507029) (lf 3285391) (lf 119307280507029) (lf 119307280507029)) (node (lf 7010591510958326464662) (lf 7084369458605781860368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530389) (lf 116559910174766) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 92919001325703) (lf 17248985305) (lf 129753378816036) (lf 92919001325703)) (node (lf 99517413499013) (lf 10201096216) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 8265042148516679974936) (lf 12953559213) (lf 12953559213)) (node (lf 14564368537) (lf 1269883) (lf 14564368537) (lf 14564368537))) (node (node (lf 11745239183) (lf 3244303) (lf 130857453863016) (lf 11745239183)) (node (lf 59927477723173) (lf 810742494416699427) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736542807803314182) (lf 8265105201110486532124) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 8559955857719852957704) (lf 1925351) (lf 1925351))) (node (node (lf 117108257235077) (lf 3350935) (lf 972874287676063782) (lf 117108257235077)) (node (lf 7084346957107568115856) (lf 1008922875703066708) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15906414733) (lf 1008911880922333248) (lf 15906414733) (lf 15906414733)) (node (lf 15638241449) (lf 140746884644876) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 4630618117) (lf 16577880275) (lf 9445624759837960749076) (lf 4630618117)) (node (lf 253979) (lf 3416479) (lf 253979) (lf 253979)) (node (lf 101717107974297) (lf 131951059927056) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106488855) (lf 109963242962996) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 7379454317793767399558) (lf 1007723) (lf 13154779204) (lf 7379454317793767399558)) (node (lf 127005875314855) (lf 963859940924637212) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 86871887822876) (lf 12953575607) (lf 12953575607)) (node (lf 14899888282) (lf 738675561106538518) (lf 14899888282) (lf 14899888282))) (node (node (lf 1225023080250851336) (lf 3490073) (lf 7969741127546529169444) (lf 1225023080250851336)) (node (lf 130303739076749) (lf 11678277678) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 8264925058224903012382) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 140746616209416) (lf 7315693637) (lf 7315693637))) (node (node (lf 30238650343447) (lf 3227975) (lf 1153030368070205510) (lf 30238650343447)) (node (lf 1482805) (lf 15033720928) (lf 1482805) (lf 1482805)) (node (lf 130855843971214) (lf 16107503728) (lf 130855843971214) (lf 130855843971214)) (node (lf 1639371844329701420) (lf 9445705820233207054348) (lf 1639371844329701420) (lf 1639371844329701420)))) (node (node (node (lf 1543577607) (lf 2007253) (lf 6125057705276382412822) (lf 1543577607)) (node (lf 1302559) (lf 963877532305375248) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 900812294651969560) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 116560447045686) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 9887652990688889487364) (lf 17248952513) (lf 130854232637496) (lf 9887652990688889487364)) (node (lf 101716168335497) (lf 819741998096760862) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115557171377) (lf 8855211860285916020764) (lf 106115557171377) (lf 106115557171377)) (node (lf 70925010313297) (lf 14496784472) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1204243) (lf 3227941) (lf 7969822192339821985828) (lf 1204243)) (node (lf 105015240155303) (lf 864791188510081078) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333745161) (lf 7896107270340352737310) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 7674737322161552801800) (lf 7449944167) (lf 7449944167))) (node (node (lf 118209782161559) (lf 3424599) (lf 9445624786226239815748) (lf 118209782161559)) (node (lf 103916265447573) (lf 6420169578360718196752) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206729) (lf 8855256905078282829868) (lf 15101206729) (lf 15101206729)) (node (lf 62129856897071) (lf 129751902421006) (lf 62129856897071) (lf 62129856897071))))) (node (node (node (node (lf 286727) (lf 13577380161132323242088) (lf 82473304375316) (lf 286727)) (node (lf 48932092846103) (lf 3211625) (lf 9445777919608686968920) (lf 48932092846103)) (node (lf 30239992635415) (lf 7822194185559232315408) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672078421) (lf 8264961095818015064110) (lf 64327672078421) (lf 64327672078421))) (node (node (lf 1122313) (lf 1112522164304265398) (lf 9445615753738217619478) (lf 1122313)) (node (lf 1351717) (lf 900809545872900120) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 7084369463003828371480) (lf 1466539) (lf 1466539)) (node (lf 123709622509781) (lf 8855401035659521736776) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 25840603766799) (lf 3178761) (lf 118761215164496) (lf 25840603766799)) (node (lf 3154485291) (lf 100066832965686) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 7822284264148849655836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 972885282054144068) (lf 827459) (lf 827459))) (node (node (lf 46732801187861) (lf 3522869) (lf 9445624768634053771300) (lf 46732801187861)) (node (lf 97318524493969) (lf 954873083104755784) (lf 97318524493969) (lf 97318524493969)) (node (lf 128107132035209) (lf 900818892795478068) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 9445408582657800060940) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 1335435) (lf 132506789224625) (lf 6125057704176870785044) (lf 1335435)) (node (lf 101715094446217) (lf 3178869) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 100065222246416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771141) (lf 131953073193006) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 110510650499205) (lf 16443449529) (lf 140748495257636) (lf 110510650499205)) (node (lf 8412490009117514285188) (lf 878288799225069596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685058205) (lf 8265105198911463276568) (lf 12685058205) (lf 12685058205)) (node (lf 8265118743802991411352) (lf 972862740790706184) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 96217938911367) (lf 3522833) (lf 135255768875116) (lf 96217938911367)) (node (lf 11068532857727317475340) (lf 1080958479508570156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503794375) (lf 131951865233436) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 9445408580458776805384) (lf 1990891) (lf 1990891))) (node (node (lf 117110136348821) (lf 3473729) (lf 9445624769733565399078) (lf 117110136348821)) (node (lf 8855301943827497287824) (lf 14227767331) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 15839297676) (lf 963880282695057480) (lf 15839297676) (lf 15839297676)) (node (lf 15638012073) (lf 7305649320498383061004) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 9463472261) (lf 64329148440629) (lf 90170020102166) (lf 9463472261)) (node (lf 1269907) (lf 131952334995523) (lf 1269907) (lf 1269907)) (node (lf 12953526455) (lf 6715317487938654404632) (lf 12953526455) (lf 12953526455)) (node (lf 103366625961301253300994070) (lf 8265105214304626065460) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 2885787659) (lf 17181868268) (lf 15570698344) (lf 2885787659)) (node (lf 6715398561535624495238) (lf 1080953531236483100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292319) (lf 900812294920405020) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1441819) (lf 1826911) (lf 1826911))) (node (node (lf 97316511015049) (lf 3440925) (lf 9076545771971115532324) (lf 97316511015049)) (node (lf 8707709974640019669132) (lf 819754092724666420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745223) (lf 7896017198347805163550) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 7305658325498614562824) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836371475) (lf 3424585) (lf 1098997068146311256) (lf 47830836371475)) (node (lf 64324987412517) (lf 16107044931) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192777) (lf 7379481350381815316524) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 82472901722126) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 2617368583) (lf 16443547861) (lf 7305649325995941199894) (lf 2617368583)) (node (lf 10551960982613777399822) (lf 10939924496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499755) (lf 1080956279747117080) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 123157516910646) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 95118293049483) (lf 17248821441) (lf 108864805060676) (lf 95118293049483)) (node (lf 97318121808009) (lf 900809546275553310) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620231151800) (lf 7379481341585722294300) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12987084341976450695256) (lf 15972917358) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 10134659219) (lf 3162407) (lf 9002839860469435924516) (lf 10134659219)) (node (lf 131404458762415) (lf 1008906383028650038) (lf 131404458762415) (lf 131404458762415)) (node (lf 128106595147973) (lf 116558836432926) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986864231) (lf 9076689871766028861448) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615985488007) (lf 3359067) (lf 8560262135479863541828) (lf 100615985488007)) (node (lf 103915996881045) (lf 7822122127965194256400) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206673) (lf 8265006130714777223212) (lf 15101206673) (lf 15101206673)) (node (lf 132507192090799) (lf 6125057700878335901710) (lf 132507192090799) (lf 132507192090799))))) (node (node (node (node (lf 548883) (lf 132507192107241) (lf 11812372500) (lf 548883)) (node (lf 48932092846089) (lf 3342697) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730989123407855638) (lf 7822203192758487072784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 7896071250339426730030) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 9739988966106397196292) (lf 16577896633) (lf 91270471270436) (lf 9739988966106397196292)) (node (lf 10773348927599370608674) (lf 954870333587488792) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548349) (lf 100065759117336) (lf 1548349) (lf 1548349)) (node (lf 123709622509769) (lf 8265105231896812109908) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9961448981879765196810) (lf 3293449) (lf 134154378182736) (lf 9961448981879765196810)) (node (lf 15772000427) (lf 109964250382408) (lf 15772000427) (lf 15772000427)) (node (lf 13490495621) (lf 7822320292945868685340) (lf 13490495621) (lf 13490495621)) (node (lf 843811) (lf 1153055655428358260) (lf 843811) (lf 843811))) (node (node (lf 117108257235091) (lf 3211577) (lf 9076770951952484466724) (lf 117108257235091)) (node (lf 132503030849681) (lf 963880284506996808) (lf 132503030849681) (lf 132503030849681)) (node (lf 8560226109437932765320) (lf 12080971828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 101164465455116) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 7158066364012550996100) (lf 9445818464106941382832) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 828746454143238280) (lf 3342709) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772813337) (lf 7822320286348798918672) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098997070630109380) (lf 100067638165556) (lf 1098997070630109380) (lf 1098997070630109380))) (node (node (lf 92919001391241) (lf 15638143161) (lf 108862791794726) (lf 92919001391241)) (node (lf 10846928735012479320070) (lf 819744752848519196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1548445) (lf 131951596797976) (lf 1548445) (lf 1548445)) (node (lf 761883) (lf 96766419492876) (lf 761883) (lf 761883))) (node (node (lf 6420178585566483398790) (lf 3227925) (lf 140753461313646) (lf 6420178585566483398790)) (node (lf 130304007577771) (lf 13087637548) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503909063) (lf 1080956280149770270) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 101164197019656) (lf 1990819) (lf 1990819))) (node (node (lf 7822230220957885309074) (lf 3178821) (lf 891813893100847160) (lf 7822230220957885309074)) (node (lf 3557187603) (lf 1008923977362178134) (lf 3557187603) (lf 3557187603)) (node (lf 16040845521) (lf 963886879764824148) (lf 16040845521) (lf 16040845521)) (node (lf 15906726059) (lf 8781388846397831544844) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 10000375941) (lf 13724904574675183108148) (lf 108861718052886) (lf 10000375941)) (node (lf 10478164980977407000588) (lf 810737552788455440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 6346391613663047041048) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610110881991) (lf 131953475846196) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 765696608578928779) (lf 16376496316) (lf 16510222454) (lf 765696608578928779)) (node (lf 8486322024707295297670) (lf 13087506460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 70922862583865) (lf 1080956280015552540) (lf 70922862583865) (lf 70922862583865)) (node (lf 15101321431) (lf 12349300792) (lf 15101321431) (lf 15101321431))) (node (node (lf 114908697043081) (lf 3359007) (lf 972874287541846052) (lf 114908697043081)) (node (lf 61027123585063) (lf 963869287243235380) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 8264961087021922041886) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 972874285662797832) (lf 15638241445) (lf 15638241445))) (node (node (lf 87421443301523) (lf 3178833) (lf 9445615772429915291704) (lf 87421443301523)) (node (lf 64325524299813) (lf 6641512492847125954576) (lf 64325524299813) (lf 64325524299813)) (node (lf 1513271053890756680) (lf 7084360466799689891884) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974509) (lf 91268994875406) (lf 1974509) (lf 1974509)))) (node (node (node (lf 4765048839) (lf 65428660084791) (lf 8781388851895389683734) (lf 4765048839)) (node (lf 999886538786652302) (lf 702645109250031640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516139) (lf 8264916047727113371672) (lf 516139) (lf 516139)) (node (lf 48934106603545) (lf 8855337980866691924032) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 9731940485) (lf 3219847) (lf 130855037943876) (lf 9731940485)) (node (lf 128104447385737) (lf 963859941058854942) (lf 128104447385737) (lf 128104447385737)) (node (lf 1597507) (lf 7379508363183486566428) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 16510050422) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14161207443) (lf 3309863) (lf 7969876235535350530084) (lf 14161207443)) (node (lf 131403384938639) (lf 12214362166) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614601) (lf 123155906297886) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 9445669789237164769288) (lf 7986798631) (lf 7986798631))) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 7969930297422576746566) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 6641539514444890226704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 8265096202707324796972) (lf 14027399313) (lf 14027399313)) (node (lf 16040943791) (lf 7305649321597894688782) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 1204357) (lf 132507192074417) (lf 114359142055956) (lf 1204357)) (node (lf 10330573028832560988168) (lf 3260781) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107859607) (lf 7379508356586416799760) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 7896107279136445759534) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 9740205143287027277830) (lf 16577798361) (lf 108862657576996) (lf 9740205143287027277830)) (node (lf 99517413531813) (lf 1080953530968047640) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074925) (lf 8265006119719660945432) (lf 4094074925) (lf 4094074925)) (node (lf 14564384921) (lf 131955623329876) (lf 14564384921) (lf 14564384921))) (node (node (lf 9731956875) (lf 3244301) (lf 134154915053656) (lf 9731956875)) (node (lf 1417261) (lf 1376419) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7896161312436369653788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 6051198663690790535176) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 3391803) (lf 9003074047650059616292) (lf 86321931657349)) (node (lf 106114751766673) (lf 13423370312) (lf 106114751766673) (lf 106114751766673)) (node (lf 1486246156182241290) (lf 1008906383364194358) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175145191) (lf 127552744914956) (lf 16175145191) (lf 16175145191)))) (node (node (node (lf 2483101701) (lf 7852679219) (lf 9076536755975767752724) (lf 2483101701)) (node (lf 972878684850667656) (lf 3342711) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1405158271937331224) (lf 8855391997673941401616) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1098997070629994644) (lf 105565196386356) (lf 1098997070629994644) (lf 1098997070629994644))) (node (node (lf 6198790635083801870468) (lf 1108019664322756792) (lf 130853024677926) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 900805692213452828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 7084261378811794538524) (lf 4362592287) (lf 4362592287)) (node (lf 104576584825608356753915930) (lf 10403086356) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44531361898505) (lf 3277079) (lf 792724804888477732) (lf 44531361898505)) (node (lf 130304007577765) (lf 954858784151855150) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 7822194193255813709854) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 118756383326216) (lf 7852597349) (lf 7852597349))) (node (node (lf 1237015) (lf 3293509) (lf 1153022671488811064) (lf 1237015)) (node (lf 16308936883) (lf 14362632278) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 1008923975550238806) (lf 14966907023) (lf 14966907023)) (node (lf 1639371844329750628) (lf 9445480640251838119948) (lf 1639371844329750628) (lf 1639371844329750628)))) (node (node (node (lf 13221666949) (lf 16443662517) (lf 130851950936086) (lf 13221666949)) (node (lf 86321998758028) (lf 900809545336029200) (lf 86321998758028) (lf 86321998758028)) (node (lf 12416622745) (lf 86871619387416) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 105565330604086) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 24740957888523) (lf 2105585) (lf 114361557975096) (lf 24740957888523)) (node (lf 128104447402149) (lf 783715955963707422) (lf 128104447402149) (lf 128104447402149)) (node (lf 1441222253865320504) (lf 6715389547731715719196) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 14967038111) (lf 13154345028) (lf 14967038111) (lf 14967038111))) (node (node (lf 7674638247921714299016) (lf 3490079) (lf 1107982276363206692) (lf 7674638247921714299016)) (node (lf 11142328850567594852366) (lf 12080930868) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729259970569) (lf 7896071241543333707806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 7674728314962298044424) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615985504407) (lf 3391829) (lf 9076897063737167347768) (lf 100615985504407)) (node (lf 101716973740197) (lf 8855121781696298680336) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712329) (lf 98967589650476) (lf 1712329) (lf 1712329)) (node (lf 15906676909) (lf 108861181181966) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 13355786375) (lf 13798700558169410289718) (lf 792724803948953622) (lf 13355786375)) (node (lf 1335331) (lf 92369916723224) (lf 1335331) (lf 1335331)) (node (lf 94905178124558540946620442) (lf 7822203197156533583896) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287332425) (lf 8855392024062220468288) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 10537246853) (lf 3293443) (lf 114362497499206) (lf 10537246853)) (node (lf 128105521160329) (lf 10940039198) (lf 128105521160329) (lf 128105521160329)) (node (lf 680003) (lf 8855247889082935050268) (lf 680003) (lf 680003)) (node (lf 1153045214564909264) (lf 17180917883) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 15944596496403) (lf 3457325) (lf 9002893903664964468772) (lf 15944596496403)) (node (lf 8781505959783715651726) (lf 954870336271843392) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311039013061) (lf 1080958479844114476) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 9445804897225986129928) (lf 15638257863) (lf 15638257863))) (node (node (lf 7896026205551489900678) (lf 3473761) (lf 9445705852119044259910) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 86871082516496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 8855446056262632734764) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 9002749776382260445198) (lf 62129856946281) (lf 62129856946281)))))) (node (node (node (node (node (lf 155653) (lf 62129722695761) (lf 1107982274886811662) (lf 155653)) (node (lf 48929945346069) (lf 3195235) (lf 9002983999846767853648) (lf 48929945346069)) (node (lf 31339772698647) (lf 6715389541134645952528) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 8855247898978539700270) (lf 14430134419) (lf 14430134419))) (node (node (lf 13355901063) (lf 16577781943) (lf 1107982275423682582) (lf 13355901063)) (node (lf 1368227) (lf 819744752580083736) (lf 1368227) (lf 1368227)) (node (lf 1564851) (lf 8264952076524132401176) (lf 1564851) (lf 1564851)) (node (lf 12691760790363645214744) (lf 131954281152576) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 17043571204107) (lf 3482023) (lf 134153707094086) (lf 17043571204107)) (node (lf 8560118009301034123400) (lf 107214062026798) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940565910847266882) (lf 8264961085922410414108) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 843877) (lf 140749300785280) (lf 843877) (lf 843877))) (node (node (lf 46732801155093) (lf 3506479) (lf 8707755005684329529380) (lf 46732801155093)) (node (lf 97318524526737) (lf 12886237248) (lf 97318524526737) (lf 97318524526737)) (node (lf 128106595131529) (lf 11678318638) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 6051198665889813790732) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1335431) (lf 132507057660081) (lf 134150351650836) (lf 1335431)) (node (lf 101715094462601) (lf 3375473) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 7379517363785671557136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470319301) (lf 8265105211006091182126) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 110511187370119) (lf 17248985273) (lf 130852890460196) (lf 110511187370119)) (node (lf 125906229502117) (lf 13087473688) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 109961363914776) (lf 12953559197) (lf 12953559197)) (node (lf 15101272265) (lf 10402988040) (lf 15101272265) (lf 15101272265))) (node (node (lf 96217938911371) (lf 3408145) (lf 135255500439656) (lf 96217938911371)) (node (lf 59926403915789) (lf 819749701120606252) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 8855401011470265925660) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 9002677715489687502856) (lf 1990887) (lf 1990887))) (node (node (lf 117110136316053) (lf 3375425) (lf 1107982276497424422) (lf 117110136316053)) (node (lf 8855301943827497320616) (lf 1008922877850550356) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15839396036) (lf 1080969474960392256) (lf 15839396036) (lf 15839396036)) (node (lf 16175145161) (lf 6125057699778824273932) (lf 16175145161) (lf 16175145161)))) (node (node (node (lf 2483200005) (lf 16577880243) (lf 9445669795834234535956) (lf 2483200005)) (node (lf 221203) (lf 3383707) (lf 221203) (lf 221203)) (node (lf 12416639157) (lf 5829873772398985314328) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254295) (lf 8265096207105371308084) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 7379454317793767399556) (lf 17248985325) (lf 13288996934) (lf 7379454317793767399556)) (node (lf 127004935774343) (lf 963856087936163868) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575599) (lf 774711505353801756) (lf 12953575599) (lf 12953575599)) (node (lf 6510321749) (lf 1153006726825377814) (lf 6510321749) (lf 6510321749))) (node (node (lf 1225023080250834952) (lf 3522841) (lf 8560036937906308562980) (lf 1225023080250834952)) (node (lf 8707709976289488486564) (lf 11677491246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852103) (lf 95668115193886) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 7231862342004387381256) (lf 7315693605) (lf 7315693605))) (node (node (lf 47830836387863) (lf 3260743) (lf 972891880533196880) (lf 47830836387863)) (node (lf 31339638579237) (lf 15033172035) (lf 31339638579237) (lf 31339638579237)) (node (lf 130856783577230) (lf 6641611587432091074604) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175177963) (lf 9445831921022773657612) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 2617319431) (lf 2007221) (lf 792723704437309462) (lf 2617319431)) (node (lf 10551816850382935736334) (lf 1008885487811190800) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7084382990303170461848) (lf 954855490180513816) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8191327264458147414166) (lf 8265105215404137693238) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 86321394720907) (lf 17248821441) (lf 134152767569976) (lf 86321394720907)) (node (lf 128105521160359) (lf 864780749256523806) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197695665) (lf 94568469331996) (lf 141300197695665) (lf 141300197695665)) (node (lf 70925010280529) (lf 15570526312) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1543675923) (lf 3260709) (lf 8560118002699601379364) (lf 1543675923)) (node (lf 97318524477583) (lf 954863187500105782) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135164195684672269221896) (lf 109961766567966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986815079) (lf 7969885227341442498568) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615985488019) (lf 3539287) (lf 7969930296323065118788) (lf 100615985488019)) (node (lf 101716973625493) (lf 6641530507245635469328) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948553) (lf 100067101294636) (lf 16174948553) (lf 16174948553)) (node (lf 1648379043718709350) (lf 130851414065166) (lf 1648379043718709350) (lf 1648379043718709350))))) (node (node (node (node (lf 548871) (lf 13577380161132323242064) (lf 6051207677487115059220) (lf 548871)) (node (lf 31337759285257) (lf 3228009) (lf 9445804941206451241048) (lf 31337759285257)) (node (lf 65424633258023) (lf 8855211853688846254096) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610181) (lf 100067235512366) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 13745036271623) (lf 17249001717) (lf 9445624760937472376854) (lf 13745036271623)) (node (lf 29140078338053) (lf 900803493190197272) (lf 29140078338053) (lf 29140078338053)) (node (lf 1466523) (lf 7379517368183718068248) (lf 1466523) (lf 1466523)) (node (lf 119311441764553) (lf 117661166649416) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 25840603750411) (lf 3211529) (lf 127557308317776) (lf 25840603750411)) (node (lf 3020251147) (lf 105564391891008) (lf 3020251147) (lf 3020251147)) (node (lf 11953940565910645915652) (lf 7896071240443822080028) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 827427) (lf 972886381565771846) (lf 827427) (lf 827427))) (node (node (lf 83418980840614172431630340) (lf 3408183) (lf 8560262117887677497380) (lf 83418980840614172431630340)) (node (lf 132503030849705) (lf 954873077803057219) (lf 132503030849705) (lf 132503030849705)) (node (lf 128107668906121) (lf 954862088324022324) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1597579) (lf 9445818464107210014928) (lf 792723704303091732) (lf 1597579)) (node (lf 119307280490633) (lf 3195253) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 7379562399781945344016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 7822239241346715402292) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 92919001325701) (lf 17248887001) (lf 11812519974) (lf 92919001325701)) (node (lf 8412526037914533249156) (lf 92369916755996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548469) (lf 8855401009271242670104) (lf 1548469) (lf 1548469)) (node (lf 778333) (lf 1153006725885853704) (lf 778333) (lf 778333))) (node (node (lf 10671480967) (lf 3490067) (lf 140753327095916) (lf 10671480967)) (node (lf 11068532865973856059404) (lf 11543085091) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490512007) (lf 783718704742776862) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 90169080578056) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283269) (lf 3506497) (lf 9445669805729839185958) (lf 117110136283269)) (node (lf 8855301943827363070096) (lf 14228414548) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14966988999) (lf 1008916278968844360) (lf 14966988999) (lf 14966988999)) (node (lf 8855486620552901755048) (lf 7969732107153134878732) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 10000343173) (lf 1675403390463279188) (lf 91269531746326) (lf 10000343173)) (node (lf 1269899) (lf 684626310546522128) (lf 1269899) (lf 1269899)) (node (lf 101717107875993) (lf 7379400274593406222360) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038939215151126) (lf 8855401024664405458996) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 9597722763) (lf 140753864851644) (lf 15839133804) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 1080949679992627228) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819226783) (lf 954855490448949276) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 1441947) (lf 6510338135) (lf 6510338135))) (node (node (lf 114908697059465) (lf 3473693) (lf 9445480653445977653284) (lf 114908697059465)) (node (lf 8707709976289488437388) (lf 864790095440904244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166964745) (lf 8264952079822667284510) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 9445480638052814864392) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447049751) (lf 3539273) (lf 1153040263674855512) (lf 47832447049751)) (node (lf 31339638464533) (lf 16107724912) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 7822203208151649861676) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906726061) (lf 6051207674188580175886) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4764852231) (lf 16443547829) (lf 7969732112650693017622) (lf 4764852231)) (node (lf 105014031999119) (lf 9664225296) (lf 105014031999119) (lf 105014031999119)) (node (lf 499739) (lf 11275534360) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 131953610063926) (lf 1777753) (lf 1777753))) (node (node (lf 10537246859) (lf 3162371) (lf 114362363281476) (lf 10537246859)) (node (lf 128104984289445) (lf 900806791725080606) (lf 128104984289445) (lf 128104984289445)) (node (lf 1153027620231151792) (lf 7822203199355556839452) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 12987084341976450695248) (lf 16375832692) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 12013707411) (lf 3211559) (lf 9076626836764408348708) (lf 12013707411)) (node (lf 131403519221903) (lf 1008913531129298998) (lf 131403519221903) (lf 131403519221903)) (node (lf 110514274869385) (lf 8265105202209998159902) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 9445624753240890982408) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532423) (lf 3391835) (lf 9445705851019532632132) (lf 118208171532423)) (node (lf 134702859460757) (lf 8855139796094808195088) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948497) (lf 105564659515436) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 792723703900438542) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419363565) (lf 101165002326036) (lf 77978150488493595035746308)) (node (lf 10330428896601853558792) (lf 3178861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 8855220860888101011472) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 8855301942174068244526) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 79791760533807327459983364) (lf 17249001705) (lf 11812503588) (lf 79791760533807327459983364)) (node (lf 10773348923200854310916) (lf 963877532842246168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 7379562404179991855128) (lf 4362575925) (lf 4362575925)) (node (lf 15101272279) (lf 8855401042256591503444) (lf 15101272279) (lf 15101272279))) (node (node (lf 9961448981879765196806) (lf 3326217) (lf 135253889826896) (lf 9961448981879765196806)) (node (lf 11745452171) (lf 117659019796566) (lf 11745452171) (lf 11745452171)) (node (lf 117111478853765) (lf 7896107269240841109532) (lf 117111478853765) (lf 117111478853765)) (node (lf 876579) (lf 76974940848136) (lf 876579) (lf 876579))) (node (node (lf 99516339626131) (lf 3277113) (lf 9445705833427346587684) (lf 99516339626131)) (node (lf 106114751766697) (lf 1080973869248479299) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560262138234951729288) (lf 900819992307105846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059760200) (lf 108861046964236) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1089541) (lf 9445818463007429755056) (lf 7969732111551181389844) (lf 1089541)) (node (lf 972861642219094152) (lf 3211639) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 7896107262643771342864) (lf 35737953558553) (lf 35737953558553)) (node (lf 972894631594852500) (lf 7379562419573154644020) (lf 972894631594852500) (lf 972894631594852500))) (node (node (lf 110511187435657) (lf 1153056760913527000) (lf 114360350015526) (lf 110511187435657)) (node (lf 10847144912193109418018) (lf 819740898585133084) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1564735) (lf 756691609286066204) (lf 1564735) (lf 1564735)) (node (lf 778323) (lf 882790748511567884) (lf 778323) (lf 778323))) (node (node (lf 1187857) (lf 3277077) (lf 135256305746036) (lf 1187857)) (node (lf 130303739125901) (lf 810743601377476654) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430036103) (lf 11275583518) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 107761266884616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7822230218758660702340) (lf 3195205) (lf 972878686393663544) (lf 7822230218758660702340)) (node (lf 7717937171) (lf 1080981569252753494) (lf 7717937171) (lf 7717937171)) (node (lf 14966988943) (lf 1008922876038611028) (lf 14966988943) (lf 14966988943)) (node (lf 16040943787) (lf 9002749775282748817420) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 11074117765) (lf 13724904574675183108148) (lf 114359276273686) (lf 11074117765)) (node (lf 10478164998020038606868) (lf 819744752043212816) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526453) (lf 7084261376612771282968) (lf 12953526453) (lf 12953526453)) (node (lf 135804250415303) (lf 7822284278442500816950) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 1155085) (lf 2105473) (lf 17181311104) (lf 1155085)) (node (lf 97318121824421) (lf 92369916772382) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702584) (lf 11275567132) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 12349038648) (lf 1843423) (lf 1843423))) (node (node (lf 114910844559501) (lf 3408159) (lf 1044931881579905060) (lf 114910844559501)) (node (lf 61026049777679) (lf 1008905283517022260) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 100066161770526) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 1153018270757945352) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615582834835) (lf 3211601) (lf 9002947957855609290808) (lf 100615582834835)) (node (lf 64324987297813) (lf 7379382255796850196496) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513262256791027728) (lf 7379508371979579588652) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175177901) (lf 11812323342) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 9597689991) (lf 65427854778423) (lf 9002749780780306956310) (lf 9597689991)) (node (lf 999903581552459926) (lf 878287699444989976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516123) (lf 94568200896536) (lf 516123) (lf 516123)) (node (lf 53332287348809) (lf 109964048269376) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 10537279629) (lf 3227907) (lf 134153572876356) (lf 10537279629)) (node (lf 101716705222793) (lf 1008895937332641822) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 7822230220953321111580) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 16509788278) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 14161436819) (lf 3326247) (lf 8560172045895129923620) (lf 14161436819)) (node (lf 7010555477762724118670) (lf 13087719478) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906183) (lf 131951999451166) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 8560262102494514708488) (lf 6912794663) (lf 6912794663))) (node (node (lf 7895918115861830975622) (lf 3375457) (lf 8560226107782356140102) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 7084261372214724771856) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948497) (lf 8855392013067104190508) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 7969732108252646506510) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 1335429) (lf 141303419363505) (lf 118757188632596) (lf 1335429)) (node (lf 10330573028832560971784) (lf 3309933) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 100617327796375) (lf 7822230214356251344912) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 109962840309806) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 9740205143287027277828) (lf 16577798329) (lf 114360215797796) (lf 9740205143287027277828)) (node (lf 95119098552453) (lf 1080947480969371672) (lf 95119098552453) (lf 95119098552453)) (node (lf 4094074909) (lf 105563317338136) (lf 4094074909) (lf 4094074909)) (node (lf 15101272277) (lf 123159664394326) (lf 15101272277) (lf 15101272277))) (node (node (lf 9731956871) (lf 3293453) (lf 135254426697816) (lf 9731956871)) (node (lf 24741897609229) (lf 1376323) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630279) (lf 8265096193911231774748) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 6789068426640514777096) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 3440955) (lf 9076861023945032040484) (lf 99516339658901)) (node (lf 132503030833297) (lf 963886879429279828) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906513093) (lf 1080963977402253366) (lf 15906513093) (lf 15906513093)) (node (lf 15638257865) (lf 130851279847436) (lf 15638257865) (lf 15638257865)))) (node (node (node (lf 4630585349) (lf 16577896691) (lf 828759098391986196) (lf 4630585349)) (node (lf 972878684850651272) (lf 3449251) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1405158271937314840) (lf 116557896908816) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1761367) (lf 7822320306140008218676) (lf 1761367) (lf 1761367))) (node (node (lf 7379382255801213173892) (lf 1153056760108089528) (lf 135251071254566) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 900827138327379996) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 7379409283991684235292) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 9933119508) (lf 1827027) (lf 1827027))) (node (node (lf 44531361882121) (lf 3326231) (lf 6789149506826970382372) (lf 44531361882121)) (node (lf 103915728511117) (lf 963865988708352046) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453701) (lf 8264916051025648255006) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 130851011411976) (lf 7047258181) (lf 7047258181))) (node (node (lf 17044108140563) (lf 3342661) (lf 972885283463430212) (lf 17044108140563)) (node (lf 12282388627) (lf 14362001475) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 1080981569588297814) (lf 16040648847) (lf 16040648847)) (node (lf 13429734148749317144620) (lf 828759097855115276) (lf 13429734148749317144620) (lf 13429734148749317144620)))) (node (node (node (lf 13221798021) (lf 16443662549) (lf 134150485868566) (lf 13221798021)) (node (lf 103364630364308) (lf 900827137522073616) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115288604825) (lf 810740302104395800) (lf 106115288604825) (lf 106115288604825)) (node (lf 118211661586583) (lf 7896107283534492270646) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 24740957921293) (lf 2105569) (lf 118759604551736) (lf 24740957921293)) (node (lf 101716705222823) (lf 810737553727979550) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441222253865304120) (lf 7379472334386467536924) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1826975) (lf 13288824902) (lf 1826975) (lf 1826975))) (node (node (lf 936845489248256140) (lf 3522847) (lf 1153018272636993572) (lf 936845489248256140)) (node (lf 97318524510375) (lf 12080144436) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333810761) (lf 8265006123018195828766) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547813) (lf 7969876220142187741192) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171548823) (lf 3424597) (lf 7674737355146901635140) (lf 118208171548823)) (node (lf 99517816152213) (lf 83572547584016) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843409) (lf 7084369473998944649260) (lf 1843409) (lf 1843409)) (node (lf 1941677) (lf 114358739402766) (lf 1941677) (lf 1941677)))) (node (node (node (lf 10134610055) (lf 13798700558169410289718) (lf 828759098526203926) (lf 10134610055)) (node (lf 303139) (lf 92369177829400) (lf 303139) (lf 303139)) (node (lf 1564861) (lf 7895990173451506008088) (lf 1564861) (lf 1564861)) (node (lf 53332287332377) (lf 116561118134336) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 11610988677) (lf 3318163) (lf 118760544075846) (lf 11610988677)) (node (lf 6789194545579406164104) (lf 10603749406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 98966515908636) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 828752501791981604) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 29139004465171) (lf 3506477) (lf 9076680879959936892964) (lf 29139004465171)) (node (lf 8781505959783715618958) (lf 1008911880586788928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035269) (lf 11544100908) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 9445831918823750402056) (lf 15638257831) (lf 15638257831))) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 9445777909713082318918) (lf 7896026205551422750854)) (node (lf 1499191) (lf 810740301567524880) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 123156845821996) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202605) (lf 9076536752677232869390) (lf 70926084202605) (lf 70926084202605)))))) (node (node (node (node (node (lf 548869) (lf 70926084186193) (lf 1153018271160598542) (lf 548869)) (node (lf 31337759301641) (lf 3309923) (lf 9445705857616602398800) (lf 31337759301641)) (node (lf 65424767508519) (lf 7084324422609508073488) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 98967723868206) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 13356032135) (lf 16577650871) (lf 1153018271697469462) (lf 13356032135)) (node (lf 1400995) (lf 864780748853870616) (lf 1400995) (lf 1400995)) (node (lf 1564843) (lf 8855247886883911794712) (lf 1564843) (lf 1564843)) (node (lf 12691792317210438467608) (lf 116561655005256) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 17043571204103) (lf 3514795) (lf 135253218738246) (lf 17043571204103)) (node (lf 8560118009301034107016) (lf 98967322124340) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11953868501719538221060) (lf 100066027552796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 876645) (lf 1044936276874952760) (lf 876645) (lf 876645))) (node (node (lf 29139004465157) (lf 3391797) (lf 9002902910864219226148) (lf 29139004465157)) (node (lf 132503030849709) (lf 12885450816) (lf 132503030849709) (lf 132503030849709)) (node (lf 128107668971721) (lf 819754099502661684) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 82472767504396) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1597575) (lf 141303419314385) (lf 135249863294996) (lf 1597575)) (node (lf 119307280507017) (lf 3457393) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925142) (lf 7896026197850478526480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 117659421818926) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 110512261111943) (lf 16443580633) (lf 134151425392676) (lf 110512261111943)) (node (lf 6641602578041397330052) (lf 734173611149213724) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581245) (lf 8265096191712208519192) (lf 1581245) (lf 1581245)) (node (lf 15101272217) (lf 882790748243132424) (lf 15101272217) (lf 15101272217))) (node (node (lf 10671480971) (lf 3440913) (lf 140753058660456) (lf 10671480971)) (node (lf 11068316684945203691532) (lf 864785690750451747) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736550504384708614) (lf 117658213859356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 9445399573259522048008) (lf 1892547) (lf 1892547))) (node (node (lf 99516339626117) (lf 3408193) (lf 1153018272771211302) (lf 99516339626117)) (node (lf 8855234388183685070992) (lf 1080980466318344259) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13960249484) (lf 12886278208) (lf 13960249484) (lf 13960249484)) (node (lf 16175145129) (lf 6789140486433576091660) (lf 16175145129) (lf 16175145129)))) (node (node (node (lf 4630683653) (lf 1108019665060905138) (lf 9445705824631253565460) (lf 4630683653)) (node (lf 1286299) (lf 3211649) (lf 1286299) (lf 1286299)) (node (lf 106115288719529) (lf 756690509505986584) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426780905495) (lf 8855392017465150701620) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 1138699) (lf 17248919741) (lf 13960085584) (lf 1138699)) (node (lf 100617059360903) (lf 963877533110681628) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 810740302372831260) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 11007123492) (lf 6510321693) (lf 6510321693))) (node (node (lf 79724190736521) (lf 3375389) (lf 8707610890496253411364) (lf 79724190736521)) (node (lf 8707655931444491223180) (lf 13087653934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874311) (lf 7379508364282998194206) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 7305649318299359805448) (lf 7852564549) (lf 7852564549))) (node (node (lf 47832447000599) (lf 3293511) (lf 1153035865628344400) (lf 47832447000599)) (node (lf 31339638579221) (lf 15033983072) (lf 31339638579221) (lf 31339638579221)) (node (lf 130856783495310) (lf 6715398563727063498796) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057873069) (lf 6051198666989325418510) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 4764803079) (lf 16443547829) (lf 6789140491931134230550) (lf 4764803079)) (node (lf 10551960965571011592206) (lf 1008913528579162128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516157) (lf 963862689435271192) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 8855401025763917086774) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 95117487743115) (lf 17248952545) (lf 135252279214136) (lf 95117487743115)) (node (lf 128104447402121) (lf 864777994370547742) (lf 128104447402121) (lf 128104447402121)) (node (lf 869299194305118384) (lf 6641611578635998052380) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106390194929471084095537232) (lf 15838961772) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 3422724115) (lf 3309861) (lf 8707691955289546227748) (lf 3422724115)) (node (lf 131403519221927) (lf 954863182198366262) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614661) (lf 7896161313535881281566) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 118208171532435) (lf 3211609) (lf 8560226106682844512324) (lf 118208171532435)) (node (lf 134702591025317) (lf 7084252365015470014480) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 7822284272944942678060) (lf 14027399313) (lf 14027399313)) (node (lf 13503521126143666995246) (lf 135249460641806) (lf 13503521126143666995246) (lf 13503521126143666995246))))) (node (node (node (node (lf 155659) (lf 13577380161132323209296) (lf 90169885884436) (lf 155659)) (node (lf 48929945329673) (lf 3260777) (lf 9445831962804215513176) (lf 48929945329673)) (node (lf 65424633159703) (lf 94567664025616) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 7379562416274619760686) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 40133315338247) (lf 16577896681) (lf 9445669796933746163734) (lf 40133315338247)) (node (lf 55528894341157) (lf 954852741401444376) (lf 55528894341157) (lf 55528894341157)) (node (lf 1400987) (lf 7896026202248525037592) (lf 1400987) (lf 1400987)) (node (lf 14564384981) (lf 123158724870216) (lf 14564384981) (lf 14564384981))) (node (node (lf 9961376916589078724614) (lf 3227913) (lf 129756331606096) (lf 9961376916589078724614)) (node (lf 11745468587) (lf 109962438402120) (lf 11745468587) (lf 11745468587)) (node (lf 14295834821) (lf 8265006121918684200988) (lf 14295834821) (lf 14295834821)) (node (lf 942183) (lf 1153035864219058256) (lf 942183) (lf 942183))) (node (node (lf 86321931657363) (lf 3424567) (lf 8707836070477622345764) (lf 86321931657363)) (node (lf 106114751783057) (lf 954873085252239432) (lf 106114751783057) (lf 106114751783057)) (node (lf 8560262142083443769540) (lf 1008905283852566580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960349040712) (lf 91268860657676) (lf 13282160193960349040712) (lf 13282160193960349040712)))) (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 6789140490831622602772) (lf 1335443)) (node (lf 119309428007061) (lf 3277173) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 7822284257551779889168) (lf 1515577) (lf 1515577)) (node (lf 134704738771093) (lf 8264961099116549947444) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 110511187370117) (lf 17248886969) (lf 101166210285606) (lf 110511187370117)) (node (lf 8412526040113556504708) (lf 774708756574732316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 117657945423896) (lf 12684992669) (lf 12684992669)) (node (lf 761939) (lf 10403020812) (lf 761939) (lf 761939))) (node (node (lf 11745222791) (lf 3178773) (lf 134156391448686) (lf 11745222791)) (node (lf 11068532865973856010252) (lf 11544059948) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 127008023060679) (lf 900812295054622750) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 91268592222216) (lf 1925283) (lf 1925283))) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 9445705834526858215462) (lf 6641530511650192507012)) (node (lf 1466419) (lf 14227767363) (lf 1466419) (lf 1466419)) (node (lf 16040730823) (lf 1080973873006903368) (lf 16040730823) (lf 16040730823)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11074084997) (lf 1675403390463279156) (lf 11812388886) (lf 11074084997)) (node (lf 1286173) (lf 684626312694005776) (lf 1286173) (lf 1286173)) (node (lf 12416639145) (lf 8264843990133075312664) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748167) (lf 117659824472116) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11476770955) (lf 17181868220) (lf 15973351534) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 10940022812) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 864796144030826654) (lf 963862689703706652) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338079) (lf 1441915) (lf 6510338079) (lf 6510338079))) (node (node (lf 114910844559503) (lf 3490077) (lf 882802294994272292) (lf 114910844559503)) (node (lf 1433647) (lf 900818892459933748) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 98966650126366) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 882802293115224072) (lf 16443580645) (lf 16443580645))) (node (node (lf 84022336846697872777953286) (lf 3162443) (lf 1153055656837644404) (lf 84022336846697872777953286)) (node (lf 64325255864357) (lf 5756068777307456864272) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 95669054717996) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177957) (lf 792716007318929422) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 2617434119) (lf 16443416757) (lf 8560027923010472411158) (lf 2617434119)) (node (lf 122606218043535) (lf 13087408144) (lf 122606218043535) (lf 122606218043535)) (node (lf 1007677) (lf 6715389545532692463640) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 7822320312737077985344) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 11610988683) (lf 3187075) (lf 118760409858116) (lf 11610988683)) (node (lf 101716168319113) (lf 954852741804097566) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231119024) (lf 8855220867485170778140) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12987084341976450662480) (lf 16375570548) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 14161191059) (lf 3227943) (lf 9445561718239270469668) (lf 14161191059)) (node (lf 96218744414351) (lf 1080963977066709046) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013063) (lf 8855401012569777553438) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 7969930263337716285448) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782210711) (lf 3440987) (lf 9445777908613570691140) (lf 118209782210711)) (node (lf 134702322458773) (lf 85771570872336) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 8855337969871575646252) (lf 15101206729) (lf 15101206729)) (node (lf 132507192058031) (lf 6789140487533087719438) (lf 132507192058031) (lf 132507192058031))))) (node (node (node (node (lf 1106053) (lf 132507192107185) (lf 107762072190996) (lf 1106053)) (node (lf 10330573011789929414664) (lf 3195245) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957911) (lf 95667175669776) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762089264516544363790356) (lf 105564793733166) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 9740205138888510980100) (lf 17249001689) (lf 101166076067876) (lf 9740205138888510980100)) (node (lf 10773348927598900822020) (lf 1008895936929988632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 7822284261949826400280) (lf 4362575917) (lf 4362575917)) (node (lf 14564384969) (lf 117661971955796) (lf 14564384969) (lf 14564384969))) (node (node (lf 87420906365067) (lf 3178765) (lf 140751448047696) (lf 87420906365067)) (node (lf 15772016811) (lf 123156577935456) (lf 15772016811) (lf 15772016811)) (node (lf 15369674949) (lf 8265042150715703230492) (lf 15369674949) (lf 15369674949)) (node (lf 942147) (lf 78074452492296) (lf 942147) (lf 942147))) (node (node (lf 117108525670547) (lf 3326265) (lf 8781695104366632828964) (lf 117108525670547)) (node (lf 97318390276241) (lf 1080973874818842696) (lf 97318390276241) (lf 97318390276241)) (node (lf 8560262142083443769480) (lf 954863187835650102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551800392) (lf 114358605185036) (lf 1621357445551800392) (lf 1621357445551800392)))) (node (node (node (lf 872488965) (lf 1990771) (lf 8560027921910960783380) (lf 872488965)) (node (lf 972878684850667668) (lf 3252619) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 8265042144118633463824) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098997070630109332) (lf 8265006135112823734324) (lf 1098997070630109332) (lf 1098997070630109332))) (node (node (lf 110512261177481) (lf 1153056760913526968) (lf 118758396592166) (lf 110512261177481)) (node (lf 10847144907794593103878) (lf 864780749122306076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592311) (lf 6346391615862070296604) (lf 4362592311) (lf 4362592311)) (node (lf 1007711) (lf 1153006726154289164) (lf 1007711) (lf 1007711))) (node (node (lf 9346855575561) (lf 3162391) (lf 140753863966836) (lf 9346855575561)) (node (lf 103915728511141) (lf 864786796906020910) (lf 103915728511141) (lf 103915728511141)) (node (lf 15503777927) (lf 6715389548831227346974) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069))) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 1098979475960266808) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 1080981565829988419) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 1080980470076670036) (lf 16040730767) (lf 16040730767)) (node (lf 130857723322538) (lf 9076536751577721241612) (lf 130857723322538) (lf 130857723322538)))) (node (node (node (lf 13221601413) (lf 1675403389523623988) (lf 118757322850326) (lf 13221601413)) (node (lf 10478164998020038606860) (lf 819734301515366416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101716973658265) (lf 7822131139562495524888) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441649815) (lf 8265006136212335362102) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 15944059559947) (lf 70926084087873) (lf 107764488110136) (lf 15944059559947)) (node (lf 101716168335525) (lf 92369580482590) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806492703664705601592) (lf 6420241642551826022428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321375) (lf 13153894427) (lf 15101321375) (lf 15101321375))) (node (node (lf 114910844559497) (lf 3440927) (lf 1062946280089419812) (lf 114910844559497)) (node (lf 11142112669538808283150) (lf 1080962877555081268) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333745221) (lf 7379562407478526738462) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676933) (lf 7305739390291907379208) (lf 15906676933) (lf 15906676933))) (node (node (lf 118207768879251) (lf 3244369) (lf 9445669815625443835960) (lf 118207768879251)) (node (lf 93089501971846011145191444) (lf 7822104113566684741648) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513271052884049936) (lf 7822230229749414133804) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175177901) (lf 101164599672846) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 10134560903) (lf 1684411689229664342) (lf 9076536757075279380502) (lf 10134560903)) (node (lf 999903581552459918) (lf 734173610880778264) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1007679) (lf 7084333434206809341976) (lf 1007679) (lf 1007679)) (node (lf 53332287348761) (lf 7896161332227578953792) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 11611021453) (lf 3260675) (lf 135253084520516) (lf 11611021453)) (node (lf 128105521225897) (lf 1080953531370700830) (lf 128105521225897) (lf 128105521225897)) (node (lf 581699) (lf 7896017197248293535772) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 17180917787) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7748434236364146507923) (lf 3375405) (lf 8707745998485074772004) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 954868685058244672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125705) (lf 810742502201393196) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 9445705818034183798792) (lf 16040927463) (lf 16040927463))) (node (node (lf 7896026205551489900690) (lf 3408225) (lf 9445669823322025230406) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 7379409277394614468624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 116559775957036) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 8560027918612425900046) (lf 1080995317913796782) (lf 1080995317913796782))))) (node (node (node (node (lf 1597573) (lf 132507057856721) (lf 127553281785876) (lf 1597573)) (node (lf 84122774184073) (lf 3162479) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 8855247882485865283600) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400518164) (lf 7896161322331974303790) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 84122371432583) (lf 16577667257) (lf 118758262374436) (lf 84122371432583)) (node (lf 99517145063557) (lf 10200834072) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094009373) (lf 7822320290746845429784) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 131955757547606) (lf 14564368585) (lf 14564368585))) (node (node (lf 96217938927759) (lf 3162383) (lf 140751984918616) (lf 96217938927759)) (node (lf 59926403964965) (lf 1597608) (lf 59926403964965) (lf 59926403964965)) (node (lf 12027736550504451858498) (lf 8855392004271011168284) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876163) (lf 7231790284410349322248) (lf 1876163) (lf 1876163))) (node (node (lf 117108525703317) (lf 3473723) (lf 9445795905419894161444) (lf 117108525703317)) (node (lf 106114751733905) (lf 963886874261880899) (lf 106114751733905) (lf 106114751733905)) (node (lf 14027366541) (lf 12215189558) (lf 14027366541) (lf 14027366541)) (node (lf 15638257833) (lf 134149814779916) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 1409392645) (lf 16443662547) (lf 1153018271563251732) (lf 1409392645)) (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 117657408552976) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106587207) (lf 7896107282434980642868) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 7379454313395251101828) (lf 1153055660596461752) (lf 140748629475366) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 954852741669879836) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 7822131141761518780444) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 96766956363796) (lf 1826971) (lf 1826971))) (node (node (lf 1224988445433233416) (lf 3408153) (lf 7231871364596804927524) (lf 1224988445433233416)) (node (lf 130304812916909) (lf 1008901984982138926) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933166964805) (lf 94568603549726) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 134149546344456) (lf 7047258149) (lf 7047258149))) (node (node (lf 30238247673875) (lf 3162439) (lf 1153029268558577732) (lf 30238247673875)) (node (lf 16308953267) (lf 14362894422) (lf 16308953267) (lf 16308953267)) (node (lf 130856783577286) (lf 14362673238) (lf 130856783577286) (lf 130856783577286)) (node (lf 1639371844329750572) (lf 1153018271026380812) (lf 1639371844329750572) (lf 1639371844329750572)))) (node (node (node (lf 1105927) (lf 16443662517) (lf 135249997512726) (lf 1105927)) (node (lf 103364630364300) (lf 954852740864573456) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953526441) (lf 819747501359153176) (lf 12953526441) (lf 12953526441)) (node (lf 135804653068487) (lf 109963377180726) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 24740957888517) (lf 2105537) (lf 127555697705016) (lf 24740957888517)) (node (lf 97318121824393) (lf 810734798842003486) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691389105) (lf 7822194192156302082076) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 13288562758) (lf 1843297) (lf 1843297))) (node (node (lf 936845489248256136) (lf 3178789) (lf 7231952429390097743908) (lf 936845489248256136)) (node (lf 97318524510351) (lf 13087703092) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933703852041) (lf 8855301933377975222302) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615582834823) (lf 3539285) (lf 7969885260326791331908) (lf 100615582834823)) (node (lf 134702322573461) (lf 5829873768000938803216) (lf 134702322573461) (lf 134702322573461)) (node (lf 1974481) (lf 7822239236948668891180) (lf 1974481) (lf 1974481)) (node (lf 1957999) (lf 118756785979406) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11208351879) (lf 16577880279) (lf 972874286602321942) (lf 11208351879)) (node (lf 319523) (lf 774702703288090648) (lf 319523) (lf 319523)) (node (lf 1548467) (lf 95667712540696) (lf 1548467) (lf 1548467)) (node (lf 48933972287513) (lf 8265105220901695832128) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 11611119757) (lf 3326211) (lf 127556637229126) (lf 11611119757)) (node (lf 8560118009301034123428) (lf 13087522846) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630403) (lf 7084369465202851627036) (lf 1630403) (lf 1630403)) (node (lf 140752589668568) (lf 972867689868099620) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 46731190509587) (lf 3359023) (lf 9445615761434799013924) (lf 46731190509587)) (node (lf 8781505959233624260750) (lf 1008913531800387648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455598217) (lf 819750800967778350) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 78074720927756) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 3514795) (lf 9445795924111591833670) (lf 1253401)) (node (lf 31339772796967) (lf 900812294115098640) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309199059) (lf 131952938975276) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 9445471634152094990350) (lf 62129856946257) (lf 62129856946257)))))))
set_option maxRecDepth 524288 in
private def p40164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23be47789bf0a454bd60128734a5e71dd4291c4f70a454bc61b587f6a5df13dc0398524a5db2154975c965145f288c51752e9876e1242973c2850f061cd2972d22f121519460b986510c0d4b8e24186c2a5c3188496a52df812e25864b092dd9482243296dd22f141127664f989d8a5b313dc291809725af26fc51f890a93bb28f44ee52d589fa160c969c0510a354b4639a88430d854b3e00a895f147e23b214cc27d24d20a62284c4f50a114b3651f89bea59709f414a52c980ee02f2963c4f50e7a154c28452c59236258a961c6d50df94b0641f86c2a57f0f3439f8045052d4af639e85570f294aa621c929792d628fc4c85287861e0344099528590de233a93bc16b0361496e0ee86db04f148de2659236a21f250437551018a1e169a826c243097e070c134485d90d6217439a4fcb8dda250626c88f993fa27fc4d648f3849209d2478c6c50cf61b9a278c86311a513be32681b99206255a0d9c1b3003606e2007c00f000a0382177c283009e1d741f382ef05590316278847d09dd030e062801701851796486843b802a23cc47844218706496a172ca3d1281023e142841b05ca0b42005c06300ca019c0308135011e023409e904d1f9643ec7ed9053218a42cc02f8365257243fc14284210ec223e4165841b083e107486c800b0bca36c2005cedd001600041d583a709a20c6c251843b0922264c19888f3213625844cac73f052923e602f92b921fe002c00082d505ba426c86c873f11f1108602f92b921fe0a14005800124ee0b3c16990d905aa108484d91070e7e1d9447cc7951416283c47988f912c2265414a843b06360c942689101104a0ea27e5c13d00c6018488790550b623f2a93bc285257d443e09e806700c2443c93b8fdd250e444293bd10f00c216c42d78fe4a21f413409e808d011e04d4032806100be002c0009285218e3f7485a8365050a1e2495c927d059e443420d842105aa1d8c86d909d0e7e49dc3ca90ed1416283c47988f912c2265414b829508760f0c1e683cf06360c94268901b22260ea4887816b00b618c40da8823044622f2942c08d011e0194030805f250a4af49549297257216c47f05297850a1e241b28fe10ae20b8494b92b4a57b023c0328061255213fc02f87890b623ae495e85390b5a4a8a95fc2dd08360b4294bd29705a14af62b392771fb14aee31286c2a5730a143be82e1059d4a6e006800125354ade1df8490a56b13fc2b8877b0a714ace1db8424a563016c0da52afa53e264a956ca3f141127a647c89e90d094aae0b581f8a52f078c631529594462652826c06300ca018402f83fd252a4a5c7e5904d209e0d9493e529587fa04f4047806500ce018402f800b000243ec7ed90c521660d9414282d305961d843c1877d05aa440c87f909b0e7e49dc3ca9295141623cc4b08295064a16748805297827a01940309297216a4aa62d88fd2a52f0ff409e806100be49f494b90c706ca3f7294bc05f07fa49f43c484ff00ca018495492970ace14e436c865d0b623ae436152a987fa017c142878905a249f40478061250a0d9c1b282e11fca49dc7f05285827a019c0309284a54b13f495252a789fa0a0c02e8032a54b176c28d4a31a5421e52498ca411261287e51f8a1e91fb23f451852a38cba1b0a950d29f141548d64159234a53f29044b0529d886231724b4c05907de06d2480c90112d1034e12680d286bb0d8c1ae8490a5371cf43ca925d0a154a6651189e8a51b17742d3490992ba1bb44848a0092a74a344a952979fb2430c1b290b0a52b43ac93e90b0a5270a14169529182d607ca947c4af04b94a3652289f4a51706a40cb8032a513064c0d18032a50f16dc2de90faa50b431c7ea85b121894a0e2ed90c6a503176c2e2527f8dba09240988276a4fb0a143c482d2a4f71f742d5491b946e246a93cc4a709d949de3b19260a4eb067c31d526d848e49b2939c18d137224d65118934943328dc50c4dfb8fa61f746fd498b9212262a938ca41136949be3c482d093c329144f049e3929227da4bcca4312f1240e48189e2a4b3091c92c526d894a097a935c38909d149a64dd89f312cd49462519250a4cf1a144f3c9b51482279a932c989147a252a931c45f0f5622f2930c00d00021cf4284925f8f2a49764da8a4114154966259825e944f0e2492c41ad835a146431d4905920a289a92dc4a309cd496622e84e688a7114c90f525789160dfa92ac0fb04bd494e1438289092149461878348a49f12c43ee88d2a47712dc91d524d920a24a40a0524b934e25265218948a49305cc13a49879486261a923c5010d8549161d883d8a4870edc18784a9092149060bc8218a47f12ac0ce84daa47b097c12d84ab036948ee1d88412a473069411e52378492076c13a523585ee0eaa919c75b0a3548c64af922f947e25aa916c0d5028126be48489ae940723bc5018718930728a44c1497f948a25fa915c16b006548a61248276a44f17f431b5225848612ec26c826b24472694910ca4512a5256e4ff895aa43f1284273521d848e03fc257825ea43712e490cc4990482136406e89ad04ae241e483894ea42f090406e8257028213764a48a4312490976123819f04b9136e123825c88cf137423384daa42b0904363849904a9484e12186cf097609a2378c0b904791bbe37886ad0ddd484621a84b709b5123e3db848f0d85) (ReplayFast.packedGroup 6 0xa14169531f85064c7a14ac745052919462808650a5e701cc979525b8492496a210c4c5084105de125817686330a1c18c42cf850a0b3a166c2850599096e123825a84c3091c13042af85060aba156c28305590aa614182a885570a0c15542cb850a0b2a29cc4ff0a710f0614483c08c0f140430342a785060a9a139c24904e509e6124827884e3092413853398f0a4ce2047c083011d0cce1438332a57301fc95c527d810e49f2a17c769272550b603680731fd550ae24584870849147e3b384f726c2147aa14c1d30065509e16f814b017d509617a942382a202eaa10c11700654e4e2ab9392a83f0b8c93742b98ed209fca0182b8869b01e414282df06ca0b3a1a3c34709020d32a0ec179046d506e96989e70d11506617a814b01754d662ab9358a82f1f9c3838790a82b052c9ba5413808e4d62a08c1af281f00a408052ad8eca500c9aa496b8ece25ac9569322a4871324921494f929e11ec4ff89a0937f0f0c0da4975934625d24b5c27f09ee25ac4df82b90a4a0ff431e81f8882b10542484923946e248c087540da5b61e4aa05c0510b064d2aa04c4d10879501e1e88c5ca727011c95e925d26b124f69c9893ca80b026ca01d2db0f29500621d89c0a7ff1b742df42d1850a0b44167841506b94ff64fb89db9486276a9acc4f50e7a4d629fdc2dd24dd4fe6032879527c24faa9fbd24b09a94f9e27b93e6a7eb4b0436181730c0d142e27a850aa7e709fc15c53a384fe1da49d143338f660cca9bfc27f272e0d549bf52f78ece4bda9f8c137012d4fbe3b38522a7db1c1c3c9526f850a49ba9f5c039041e02629f4c12900654f9e3218524a4df106c93753e58e764c8a9f1d25d26454c4648a93110f254f869888914a7bf4b7404c53dd82ca08140e853cf84564f3a9a1c0852685188e31186c2a7b716ec361533989fe02143308538940b01bc99c476b85f24f62008c76b0f5e21ec51a8a3b1482268c502893d0e3200440e853d990361eb250bca41142d4f5e9bb85c2a7ab098c0fa53d3880e4aa404d491f947e247a510ca3714414cde2078647266e4e0a9e8c22d279f013406053818ea24e029e6c0c702214e063169380933329144cc847aa7970594102860f008e06329e4d38f272d4f1e9e18094a757190c9d553c58e0a148a9e1c91513462724290c4f70a414eae27b93aaa783184c6c653ab8eea4eac9dfc40527054ef6116804d01794eee3d580bca6f701cc9bd9382a7730a1493753b78d3608da9dac88708514ece10f80c0a763013405d53a180e64e829bdd37b12e94ebe44a80c4a75b221c334451b89fa146a9d5d3670a494ea6291938f82224d144e149b5936a2904039938ea74f011c30781650a1607444d98937947e24da9d2c70d0e0a4e8e20282b8a7434de49b3809aa73f019c9bed37d0131026e13f809aa73b1ebc3de427584ea4c329cdc16503a14d0e3bd84ff0aea4d0a95cc36525714e6627b840f26a64e0c9b3d367138d4e5e3b6852286670d7c19980d106314e562b587aca727268c51d49bb850a0b4247ec03d0c1a4b4c42688fd13754e463db8734a71f270497952f9a6fa025204ec00503a1026e3b992f88003026c000809ca71b0884955538189fa4e029c5c94912a94e2618b8490a5bb4b744da538784b206da9c2c03d25a54e0602d9380a70709fc3ba82b8811f1df404753818b02146a9bfc9c726ce0ada9bec91526f7268c4e492f2a6f313dc3b886410a494dde1b392b8a6eb08c417a80c2a6e720e443d537194221e52509ca1312e94dbe20283d125524cea9b6c017004e1d6c315851aa6d71da4202933b25b64d929b4d27113814d9e4f98972a6c7271c9b1878e91df23bc4d9472b8e561fda9b2c7390f294d869b08794a6c727cc5085361a59a282219ec33d04b24c6a969c4f50e8e1834285466b89fe15b496946698cd21af4335535f8d224d762fe8666a6b720f43ad8734a6b3183c28553578eb618ac96a523389fa48ca9aac40f2675284e4d18a130f214d4e3b886470a494d469918067269f28449a6c099122727cc489534b844e01dc060442b8f0a01ec29c44298852121421552bf84fa4afa99dc27f26754d2613f840705724b6c3cb534792de4d1651b8922a687195c29c53418036005c0f9533f802e07d299ec27f056e4b9404c533b8ed201bc15c533984fe0594101840505724cde0e889711277288c49d43fb8bd64b0a1fbc3fb08fe0fda937c08724dd4cd60cf86368bd317a4999c6d50e014cc60fd9015041e43720fdc20d042640720fbc1fb004607da997d13721560f54814532d9e323cfc1ea8f2ca65712ec367910ea6534ca480e90dd0406415a994d329202a082c805532984220814828532782d606ba2fbc5f70d4a239c3815325805203b491e497b945225ea991c7670f294c86185835aa63f1d7c157531d8c4e1b0a98dc0cd020109de241847d0dae09da98cc12700650b4e26584cd05a54c5e2648422a62b05ac0fa53138e361c743fb53119346284a14ac27d00820c9414a530f82d606d2986c0cd02654c2e36c86c2a493092492486c2832f065c26d5309850a1e1c1695307872a117c06242758dba09d24c7ca3d131d49fe266927ea60b1844641425f848e097a981c45f09cd4c0636b86fca5ff17fc42352fd909a282c516ca4114594bee143831100654b6603392d8a5f3101c15c52f79216)) (q (ReplayFast.packedGroup 6 0x2b42e1876b02ba51faa32d427015a5194a3d822d04624d5c2e1904b213a50dc0ff87990166027c0ae93bf291342848079097214e4dbc849479987ee306c84b900f07a2429a3cbc7990e0a1e5aa42c6431b5551eea32947b04565212a43c6d704e5521684e9437284e02b4a3f80b3013e05742e19485277e424aa42d09b09ee4bcc4e0948180d609fc8078f8d2096059401f80c9087551ee84e943728ca509ca3d8079290202cca41d3e502b95206056947f986a51f684d909f0c86412aa3dd465284e02b4a3bd093212e51dc9bd909aa8f31d5c2d45477880a412aa39c63124655196028807b0a721c6c28d86a3015a01ec21594530a721c6c028851b0b8a1af4a39946502ba51d623180bea8e7014428d946505ea4f3ca38c8630c6d51ae03d937ea84f0144a3587510a361a8ca13807b284a4272a13d46b00a21d4428d86a328d6509c84e546f8ea251b63b585c2a8d74274a35807b274951ae84e93a500a202b484e853908561c6c28d946b046250faa35c6a328cb08dc31888baa78b1b7413953a7880a101c83b4ca391f625ca61bd3c50a1102b6a3293a700ee02b49bf8ca3009a012c0288c3721394e9e03b80ad26fe328c0268051003642749d3822703ea07e426592290d7a1b5c35588a70c7151a67f9853d1fe1519e47689b2a8cb01dc651946380364d4261bc227015230dca1bcfd102723e3261bcc3528664b0c31a8c37186619bc84f40ad9946006c03b935100ee02b41128227286e425aa30c96f057502b603b8ca3003602b49a8545fa4ba5152a2ec06b021e4d144b793f327061da48c1545b924625baa2ccfaf0aa63ea2a2bc769056d27664ec8a10a8ab1cf43c954538f0214e2a28cff70a8e3fcaa27ca090f2151360fb86dd0b81512e7fb85531fe151268a28553227d511e8aa8553229d511617a90969947328c03b9097044a0304a21c2f5212950fe850855d213d4d9e9b39382907b22fc41e88bc994701dc84e8ca301824d2c10f943726fe170ca129433287e1dac84a543fa01e427c21787510e9e426431a83f7214e183c1e88e3ca86f427c84e90a1286e170c961909b287e51069df9094a87f1d9c2ae942d2126148c9d092cd1b5a42a450486e5140e50f6855888d214d50de850855d286d328e65182f9212950ee1f68632a87300fc9fac60f0a0d38169fa92f29947381403b909d1946089c05e9439212a01dc16f81511fa24d4484d90931f1a01b40b1816b09ee09fc97980c9201e27049a9c03f0875328e7028077213a50e49a9909d213e3f4496190a126a2426c036876702d6148c80792cd042228246508ca3140e190437290a7215222348555353a87207fc10f80b3213e3f44850909b201e01b43b393930a464264966935314121b9450387972156429c2e88c350c822234854543980ee50de29c933927321e04a1acfd12327428484990a9232642928c8c16b26a1381603b909d2322089c05e8e05212950ce35e85c0a8634e649d2d0a10a8e426a702c227085e01dc17c82df07420e2c7e890a121264d442a3855302d6426c84c900f0a724d5c3c083f7214e42941e8880306aa38128c8c42f00ee42748c893a5284f4dfca12d09f0a8a426a9d2c2ff27324e928c8c07705f20b7c9d29339232215748505419903a0e923ddca170f75505e0728032a8271b5c914525f80861cf492f92c6a80b04449a382b6a74b4e948c0854723194fd64e48975056d4f962e193bf86ce4eae3c182cea74f4e9c8c0853d22e54e9e2a8854522e14cde49a8014a32701ac4019336a3233fd48c69143232601ac8c8809aa6a307d40fc84cb0dba48a28c8c76900d625cc4e391912302151c2915191a45e28244b78a210ed214e43c0935123214e962ae854523054e663c48538a6ff1dec29c535b821a10ea9a9c7670a462714966929914121a2499186090e6e146a9a8c80306aa505a9a4c205274d4cf692393f485a30b7416848fd8ab223f299bc769269148f6032933ca477153c9a85217848e48f2522c49f242d290e3b4940494831db49bf4a3f80ca4f4a51ec073266d28e603993aa946f01fca134a2980965092511c0752831281e2a593e48ed71ddc3b549ff80de4e9219ec149067927f627e935a93e701cc9cc49f189ee4d4a4f7c073277d27b640e92f0932b09f44ca425584820952132c24304c909ae121826a852709f4149429184fa0a4214bc27d052d095e120825684a3090412842538482094a282c4f50a09141e27a85068a1b13d428649eb886248ea134c24304d1099e1218266857709fc15d42b384fe0aca292c4f70a490ade13f82b6856b09fc15a452789ee149a4d8c557282525764d8895c92a326c44a8494593622512495c9b1125505a64ff8168934727fc4fe494393fe250a47fc9a311fd265e4d18996922b268c48a499d93e6267247dc9f311f5271e4f989c6923b27cc48e4929945224a24e5ca3d1395262651e8988933f290c4cf48f7948623da4d0ca451341275e5118a3893a328dc4eb4919948224622cdca3f0b3523b651f88ec8e33281c38c46bb93e21aea4e7c9ef0d7526864f586ba933f27b435d459b939e166a4cec9d10b3511ee4d0847a9337267423d492d933e11ea47bc99b08f505a64968168802b23dc00a48f591ea0052476c8ed002923ee47d801491ff23fc00a539780da4e5a9c1c073270510ae27f842a85a7) (q (ReplayFast.packedGroup 6 0x1e5c9b291491012451c462914c949b160c29d909d274a29348c092f3259a28242d1918f1c371ce4402879293fb01ac15c93f313fa1cec4b9922f138e28249798797230e2024462918a949b14ec84e85a313fa101c84d92f3259a28243cb9365140e20248ce919b111a467a4fec06b05724fcc39c8973230a271c97948ef815a029c05c853b0aee15b44774923a2ca1da4a3a48efa142424c03588ef22e6419c1fe81f903ee05cc36e8eff0d8523be3b4806b2132419c9c983fd03f205ac807417b85ea02b405380b90a7642740bd8a4d1f62248c52789fd228223bc89f49fd84fe1e644fe84f522e1293e7d58fa51f524bcc39e92cd14124c8a4fec0c900d64e943cc917100863972491c53b0172293405380b70162160c52789fd0422248c7d58fa51f0a05ac70d937a924704e40648fb3228240ac03687670a464c544e1826312453ece3cc909a9f63458489e87991f4d293e8c091430f323eb2526d183228a1e647d749fd949a3eac7d2806d27421d9c9798a4126f63edc9668fb307fa1dfc50481f9140e4d940178fb51f621ec44fe4a4d8272293c5ec8a4d206601ac9d28799205e05ac0fc83fd05724fcc39d8971230e4a5431889bf087140ce8a0806d0c821d9c29189d922964b348a68a09111a281c8a4502f819201ac9d28799206600fc81783fd080e07e48c4816311f628443cb879510121cec8c5888d230d40be01f93a500d6032409c93f312da10ec0b181f504c651723ccc06b019204e4979937b13860ff49a281f704c6043a0bdc2f5015a029c05c80b7213a15dc2b68798801f003c8c9913d22ca50bc817400f89ea450c81a8fad231a09fc035803f0272032451e89b3136e23b448d817b001d464e108902b1f0a40dc839c76924bd419e39e82b89ff345d489f8fa900d61da49f981390192516a72eca3d136648bc47693f302c6386e1fe81f893b3202437285d913b21e5a3ccc799232234be80790970422427a3ccd43726a22934527816302d605cc84c879920563e1481b806b0192010ca494799a132293452780470f32450c7d6918d00d634ba3ccd0990c1e18d45eb40ad815a01e43cc8e1b0186030402593992905386ea4e80ac9aa306640bb4ae98e761e5251ec043258d0bee2079372815b3f440569094837b1d1c28540ada12602b43cc82fb037a51ac17c909b00da030c0a881350eea4bcc4e089c3139249c49a28975147a2ba42e193c50eee1dac40d871d19420ff415d834f0fed32866508d6303863972650c1c7038a3542574cca10c8e190c854889b213d28f67c480c902220d54839876b0e6e1d448348a2180861422215c1c70a4906f67e880ad0f320bec0de8a21015a412a0ded095037a0bec05682f528ed06f617d8799015a427403d94530856030c0608135006a0144025804d03792886510949b14792486404915c837b4f148258069124206f46b18aed03822ba40648f8c837b01a48509093037a07147c6909904fe2e44697c0c9292524860348a8d21263e34852948101920d544908110947b318c6d581c51a5d28866318dab038e3652215c2fb00f6514c2159443232642723f3d06f20c641cc035835510060adc4b7922f144228249f687e685f71e6484e906705f63fac03c939928d2514402882e701810bee05690671f9a509484e8ff911660bec833909d0f3250940568fcd1ff251aca3493811f8e4d5c7fd8fef07ee080ca0342fb815a419c7e6909d284a3fe4a35946927023f1c0b28ff305f63fbc1018a3d1c353fe6a288ff7289601ec21594530ed24d5c7fe8ff91ff6103c401873b14264cea833c79920ce01e49cc919700f20b9c060804b01864f5c0ae5197a0ce01e4a18909c91eb23d40885067a32e419c84a909d28de52429d2c7690eea460a8cbd09d274a419ea128799015a427403d842b26fe514c29c8761284e01a483380c101860144025813528925164064919706aa50d4088840f268a5182a1ad1990aa645f28cbd1970aa645e2833d09d015a1e64a12906700f64dfca12909d291a0bd43cc805126ae02f40ae85a31162232aa13d48b20de418c839935700d6200c1aa90750e76284c15b506780f64dfc83382ff01820144a23506780f6419ca1380c0a0cf01ec9bf948d00f610ac9bf94530a721d84833871b26ae4b5431694452912080c807542780a2523a833d067291641bc8319073274e4d5c035880306aa0aec83a922f0e76513aa12d09d284a01ec9bf943e9c37226c7fe47999c3650d4a138799015a012ca42949700f202fca4ec2df212952664e885d6a90b08c4a3b547f894a136a744c4c704e1386e7e880ad284e50d470d80b32096426ca42909e9c3742742e192c3278a51fca4c810b28fa386c74487f10ba23a2aa4dc4cb04e15266a3e8d62a327464c84b5475a2be40bc8b2939322c550d6a13807b28a64e649bf842b0f324274a1a9475292f054484a547580f6012ca3a5427a13a509ca479491213952561738079017d1e663cc85a6a927519c9634ae9821e2ba447a5491a13614f484c548f80f64dfca46d0990aa6428247ad34511e9522e837855320d151ee16f8079277d23be3b3806d008623bc9635077a0de419c834907720c61cf40358a42a86b50d484b54658e7a290a3cccfd1284e51943a8946b28f608b41189357213a50dc2e1876b02ba1e62a3dd4650ea2509c84e943728d6) (ReplayFast.packedGroup 6 0x3fbc44f8ffc821f248c00780a7015a427449d858f212614ec9d2909b25e64b345048799021e04d4a1b90a12132386c39e90a30f1e0d043fc88090ee60eb2087c53b274a13dc97989c11392270c9a292cd14122764850853b25e64b3450489c3268a2704938806b274a386c514815113e60454087834f06aa000c963917722f20d0440b83a693e7054429d92f3259a282411889c912ea01ac527909920961cf40e281c30f1e309c15d87f9089627ca527cbd9113e412c32390a894534bcc9668a09138249c49d29099147a293a4ecc23112ea01ac13f8077016250dc51489d9021e03247d48a4f8e7a1e3c40488b11f712766938806b04fe098c0fa81f7262a058c1fe82bb021a10ec4ec8fa9008e3e124ecca3d007e40c23ccc79921424bcc4e48975274a425c03589d9274641a23ccd2f313864d144e484f700d609fc03b8227016250dc5148799149d2076272881d075529f627283ac93b31cf43ca8a0b141249c44ec8a3d00ee089c0588a4e9277160c84f49239fa2424c056800f0cda163c05393a5124624ec8504a2980ee02c47d780c9021e098c0fa931502c640dc01f88fe93e70d3c1d5493b815a14ec84e893b286e426c97985a3259a428c5048e1a92774274056853b127627cc17d909b25e6270c4e885d485f719b4056853b213a426c372947d20964bcc85589c513ae0bea507c94924290bee44c88a521520bec85349f380ee02c4a1b909b09ee4bcc4e089c3268a01ac13f8f8d0192043c13181f5262a058c9a9900e927702b4112822b03fe01ac336853b213a426c807947d20964bcc4e2893b25324f74343840f0dca42a444c90aa92474284007892293b301ac91792cd27464bcc8354923815a14ec84e909b212e4bcc96693a1141242a43cb8a07101250f2007d093001e3f42490c41703f1210e03793a28ee71394855417ba8c602ea058c04b2845003e056856d00f615dc053853b213a003c0588a2902f646348b990731f5905ee03d8a2902f642648508769257a282c9388a3d1f12248c7db8899286e27647dc417b80f628a4035827f213213d40bd8faf0272032402187731366274c28385d50cde19f46334773923e23b4087816327a905ee3b4873d257a4e4c15c8a0b07fa49c49c68920816302b42b68577045605ec84f400f815a15dc84f909d015a14ec2b6806b0aee029c0588773001e210c0a890a10ed239745058a0924e248bc9f989f3147a3e242028fa693e741a4202915e9087003c3b9807b00d602ec02690a10ed2210c96d8e5c801f01ec3b9800f02a2464485087691cba282c93890992726248651e8f848ee71dcc83b84291242457c8b6916512471cf49564921a74e082c62f477380f601ac13f800f02a246444918d2f0ee629f48ba91991f5e4d4404d80c90086058c65147738ed201ac4918d2f14fa4d440b1877320ce4e4c203903a8ee701ac13f917d20623ea404d80c9007e328a007c06b00f602ec00d804b009a07d40fc826307fa3fe4833800f1f5e04e45e840b1815a01ac2b680a70a764274058877321421da472e8a09245e425c9d1904a90871da449193a320d24e4c8064773843e05ee850876921324e4c80740b180d615b429d80b122da46648be876920ce4e4c9d3821f207502c62b6853b016241dc214840f0c8a3662058c77300d615b42bb853b043e51d4203909920ce4282053c0ad0f5605ec8aa817b05fe02b484e80a70a7602c489d915113e64bcc8ad92cd141222644908796816314ec2bb856d10863fac7fa8ff100de1da439e92bd255a0ae45078ffd2532224c44c8ffb1ffe18340584843a12601a43b49153229e1cf495e92ad0572283c8ad929911264564306889922ba02c63728689038e1a0a053c17b015a427417f853b014e44ec3b4915125e64b3450487970f2a4d94404873b22ae45744629158814f029c05c80b10a7615dc2b688431f9a3fac7fa8ff10ed21cf49c98fc702d64e341fe8441057206d4304929a9087424c8a9914f0ed201ac39e939305720ff4832938d205905ee850817b05ea02b429d88431fd63fbc0378769274610144b989c7057214ec39d873d1ff63fc49ab856d1fea4f9c7f9484382f602b484e8843212527f6291880326c5210e17a89fd1d860bd48af873d1dfa1da4034853b0f2a0ae49568a0907fa45b491792cd056e4bcc1aa916122d21e144214ec38ed201a405c853b274610144b9922f138e28249798eff1d8615dc83391709dff06ec10592bd1cba10a48be8645191d3b0e83391729cbb1e543cb873b0e7a20248bd888d22fd27f617a853b0ada160c4fe916122c627cc979916d259a2824503916b111a1e5c404916e93fb1da420289fc82f705ec7e848ef94121f9e96692f282f702b429d909d02f641bc83187690fce41ac97992cd141223bc526906891df14ec2c1906d140e1e5c9b29075101241c446290788fcf41bc831876900d60bd4761853b0ada41dc834878520ce0ff43f388438b721b0c421888a82f702b405c853b11de05ec77f8e5d228244fc0368fa58ece148c39e93609cbb4e940358fa51cba4fca7d2c973245e271c50492f322e2293639e879482f723bc0bd80ad017214ec5268effa30645149bd8e5d87fa5132526c2f50a7642745269161227a1d9c97992cd1412168c70d9166949b160c29d909d149a45048a1806d0ece148c9668a09140e)))) (q (q (ReplayFast.packedGroup 6 0x13142765371879626629b1c45d26b70e7c06253598eba0aa290fc4c3087e487a9a9c2bd06e91126261844909d54d16032854d0eea026496b8524a677087c98a52678422183c02392670a154c463a9804f05554c2e972857903c60302972c57928d54b263a89394a55f451c1e79078a55b083481b896100014a6e024914724d24b4a92fc053036e48d612386c2a45701f4915519f8eea0ada8cec16d0781466e39f803b121a242c94f922f132a0a5ca2b849b06164662005c099001600028ccc76900ca515c8cc93f2930326041ad5199876212f48cbc35b130624b240cc8190f59464e9ef92d2a31f00e49f592dd26b106f630981bca31b04d496c437380fe0dca8c4c9131422461e3b48794a30b0f0c14b51838ed24af28c0c05322ea06dc92994169fe700e42ac8ff2a2fb015415541cf921624dc917890d04fe40cc20281650e220acc9ad81ce85230f3414851618ebe45828bdc961052d0bc602c82f0937f1d2c4df51798db648a2420c841078145de02984fd0c6200cc07681b6a2eb014c9c34fcd8ebe01747e651738106106c4dd43eb80b20fac15384af264d45c602c875d07de0ab28b7c039041a48ea8b6c7b5063145ae01e8098a2d300dc03093f0a2cf05ac1f281b4a2cb195c2b49398a2c70ba41f382aca2c3017428d515f806e1d8c09e915b900645669888096a2af16b436146538ca6455632786c29d873b0c14b515192264dc28a7c213000127f63b189fca29b01747f5514b80b651ca7f5c2db1fd50bc6178875322930f941565147879e451a837c76f006e04dc83751478e920a5a8a2c74b0a1145063b69140a28720ac2be87aca28300dc09e92d8a27f1dec3d6513d876e109a89dc29720f34abc21c4ec39d86063283bc16b11e541d63b782b6a0e71f9c4854d95885210146ca50718ede019409d906f86aa025c836d2e5056d0f86064835502210d760418fea85a30cdc168871b055a0aac1ed833106ba124420c82ca866f0cdc1f082a6a0d71e24167506986621242833c36909be48d2832c037026e418e030939725ae025281dc0790181245e48b80e2a073089c9645037808e0f3414b50358b1a013c179934aa06701bc20293f2a06327744e7502f8eba0ab27c0cf81141540b61db84c9084d40ae0d29226a01b075c0bb4fff80ee08940604ffd85e6013c03c8fea9ff71d4c1554ff98bfa4c2a7fbc0490e963fcc1e68ff5937a240414b4ff38c1e142a7f8c7e712bd23be4778792887b0f3495f92af08793fbe3a592cb24d2142a7f5c77d0ea63f364dd82cf055a490c1554fc790561eb27dbc75f05553ed6a3d85c29f670ce41554fb1840a27a63d9864313d227127d6c165019200fc7d64faf80ee089405d4fad89ee50043d94fab809e0a9a7d4c7691f4f4afc39f8a3091ff23fc4e485269f1301e416f80ba9f0b1b643314f81a53e0a5a647c429041610146474eff80f615e405f4efd8dba23ca761c93512c939760288585017d386e25584da9a5f1e4c5058c37a4e21422613c73f0f29293e4e38a1114531da452649bf8092142c14b8609137d283647b898d082527ce03293ea93cf011c9fa49d98e7a4f8c51e493b82d6508498a437386e64eaa491d45f1479073e0b28203039d1ece03893e68f33216439a400f801e3f4219ac335019f1ecc06745d580861752344c97b12591a0e375899f13ed17562eb89d513a649c49668c3687d305ac958417b876e0fc208ac3bf25fd044e18b873481631af42e24009822a002408940ad8d7e1702007c00f016201b4056853b213e16342c190a11f4a4262007c0b10a3a003c0bd83e900f24f9484a43e985ce42820bdc66d0162427428e800f015a14ec3c6858f02f61d9c0368523259a282470d83e9286e168c85143e98ece01b429192cd1412386c4e189d107d2200c3c785d90e761b9485390a3118a42aa1f4c079288242920bdd49d001d033e0678318816302b4058909b0aee427a058c00f00f202b429d909d293a05ec84a943721364efc05885790ada4ee485281ff214242641fe876310061cf43c78a0b141a49c44e889b1201e087c82580690ba61cf45058a0924e224dc9638505000a19bc0e8417ba12a003c03c949d277e05ec2e180ad0af2428217dd25d0f1d05ee84e80ad001e527403c93bf02f614ec84d856d214a42643b1873d0f1e5264506417ba13a200c8524163898e13b2087c8690c65003e84a800f1fa1029e34489e70a0d003e849800f014e043c056858d213e4274056827f00d614ec97989c525321e6449d89c1123249c427b85790b1a0bec0bd80ab02a23e3449180c90086038421d8507049e058c30481b085f750dc02580b1004601dc825947d05f61a1c341820b040a18243069097201e06d41f490a685f71b942e890ab105232b410588af212d05ee84e80ad0a764bcc4e189d10f3224ec3ba85790b1a17540bd82fb209651f484b820b17b124ee29d858d213e4bcc4e29299138249c40ff893b043e412c32186850d0e183437290a7114242aa49dc93b0d121a1c306860f0c8240e4447903a92771b9480790ab008e4b4c45090a69247403ca1c8f8c8f33161484c417b80ee05ea3b9c3c308c9043e056800f0af2426a007c0a7015a42740078923021e3fac7fb8ff51fe64e94a1685831fe214ec354873d136a28f47c09323141248bc9668525016201dc7e693a30c8e) (q (ReplayFast.packedGroup 6 0x4c74a1e55a98fba2342ad3c5df0b51569698680810b7d20be3d3882eab4701e416f80beab43013c1759490ab3f01541a182aeab3b1d54973559b80761cfc91d55998c220f540c6559782da2102a2bc06528ad56562b98152937f49c494f89beab274b9436c87510cd656462fe86c2ab1f1d442b580870a363fe49bf558d8efa0b9ca4a958b8bea1eb2ac4c07702d6087c0fc55879d5e04dc75c558587aa0a5aac1c07313f9560617483f4aaff143c2cc540da81a0adaabec5db0b8155ee20282b8aaf316bc1bf534d88ba0bf297aced91dc614fc76e4b13849609345898b0f006549a63a592689feb1d2c0248ff49c0b01cc7025269809249a2520c07314813fd60de83d51fe92c16024874b25952c0e125824d16062c1401952ad804e4bd2934c50924d24b2a81bcbd3041a4d344b34e058eea38125f2c74b25592f4e3a59036979f2f3c5e9818317c92f3e0c58185179d55de4af893703a13b9e2d18ee6aaeb1cf428448158f6220543fb556d80aa55b2641c61107a2320a53ec0592921208e4118a7caae70e940918158aae3014c0ac554790421df4aa3556f843e02eaab6c75906860aaa89fc8210e9a44faab5c483091a55a643283f8aacf092c126872d0e5e00caa48c33b2921559696e93eaa2c71d748b1556393660d3cab155338c6254ca761c74907aa3b0aab1d22f056d558620292aeaabf1d4c41582ed0f5955764b092beaab748c496545238a86148aaacc0530201054e0a99557809602faaaac24b049a0a140438032a5bf4b7c96555538d7e0934124813306da16faaa8c2070001248e2a98922aa9f0d543b79404aa9b1ce43c9554ba446135a835c08720d5457e2b0873f22bd55264bd89aaa28315248a05337a66e0632aa3c74d0f5955162a68a38aa8708243219344aa4f549c76c554191be13b2a9fd2690a1154f627f85c0aa7713fc2df48138f62204c3bb87f69d6b13f42d34eb18496093475892a71d69141e938843b02fe141aa82c859108d3ad601b803d1d694b1676c85431db93c3696280e29e1711141fa4f099e1215342a18f0a9e133c242ac8f0c9d6300ec01b8eb094c70164a824a6194c619bc53055398302346a61bcc3712194ea603693a8aa6f016c99355358496091c02c81b0aa670fbc0db52e78f624b9aa98c7650f2954be033952d842602625a4c3cf080e2d2247ec74711f954ae45388ad119d54a63fd8790aa4b549414a55279dba1504772552592ce244c00555238a124b7404b55218d9e538a9cdc63d07fa018c100939aaa3f1df416746558caa109aa8ec4bb09ad546e3b392d8aa3322844695517838a099a942c4ad25093f363c480871f9954560d284570471544e36d888703de199aa88c8db09665344468885910d9543e4c789a8aa1b1b1c9d3550ba4b2014ca5941e783ce07b401955098be21f4ca83c50f0b4954161f794c090db1f3c3e2873490bf217c4368734aa07132c36d81ef11e5540626581db04e153fe36d81dd04e553f636d81dd11e553ee26581eb04e153e63e985aaa9ef1b1ca6e54f589661f4c2ef88d325761692a79c6c729ba278c37554f18d8e5374a77c9e30dd953b64a986eea9d71bbc0a094e992562802a73c75b2296146ca72c0fb04c1538e135832f92a61baa195c32f08d60caaa69c38d29a5538608185c6a9bf177c2e254dd893e037412b54db8d9e3582a6cd1e71ee2150c8fa54d791ba535643194d0a9a70af41bc42c1858210a2a68c4b3119d1bf636986950df9533e2fd86730c31516e05983a128b553360ce83f6a997125ca3954c98966531e46d88cea98b17842d354c38966236c46854c18eba0aba1bec6d90a6a171a1bcc37d090e0de2a5fc6d903ae1a6c33354bd833e096aa5dc7d30b4952e615e8428a96f067c31a54b581ea4962a59c4b309b552c625992590b422342a57c0f504b552b63028176a9570314a54c4c5074d529e23094a591be13aa513c4c5144d528e29a85c0a9431314a41c4612905527e25388d0a7af129c9eb549d91ca1bfaa4cd3b90b85525e262838f09cd524e06a8326a9231d641554453898a114a395c7250e55523e20d80832521523643283f2a6b7117c9ad548b8eb20aa24c2c95b1309522625293aaa90b048c2f0815ca907129427554818eba1d64469547d81ea49b2a3bc38909d951d643188ce88a70e3c229547386160cb2a37c08b060551ae25988d0a8d3237437f546389660972a30c0d524b151762f6945ca8bf11c41ec545d8fe2048c2e2545b88c61e9c183545982f2185aa28c5370b85513e46e944d90ca233aa25c6b50c31239e16393168fa323ec38c47c78fa21f1c39a45e991ce17a2a24c6a7286d511e2309424a88b0ac40918374a887111c27340f191be128ca13941681cf03c407343fb8d4e0fea073c0e70065510608d80d2a87f0edc1fa543d8eae146aa1cc4b111ba233aa1bc8dd27cd50d60d28636a863263c4ab542f8c0205daa16c95113bd509e92c834111a1509646f80c4a8470a6c1f9537389460e0c9b954218bfa1992a0bc4610189501e33683faa80305e41fb53f5834a0fd29f8c07f00654fb635393e78daa1bfa9f2c6d527c717ac38053df8faa23429eec0f706914f5e47588d0a7ab23ac27653ab8986112c2755387894e4e1a9d3c18104a94e962458344a74717f431953a18356136a9cac6d30d2a1bfa9c3c38f26e7) (ReplayFast.packedGroup 6 0x131c27556d98f061fdab6bc12d27895b563cd88bca723177c41848478c0621fc42d88468f8f1f1c9c856d3a17e101c87456d18d3619a2b67c5411ec55b361db8422ad9723cc03e9228ad9302ecb62804d04c1433e8568fd506aa433ab63c24904ea09c2b62c04b01755b0e0968270ad375a6c03b81f2ad8314a4b5fc6d90b7d5af603a80bf003204cab5dc6070d855ae62e78142ad6f1b7409685c4ad6b0eec1f956818dba23ccb409228ad67081c7bb56b18d3608eab57c7ab06055ab604193bead5701f494349bb80f226eab54c53b0f295a9e3dc8810ad4b19fc10e56a3910e07bc21356a1837623cab4fd4330cc95a7625b843509ad366e63484351b355a6e1dc816b07e15a6623384d90932341662784351a095a5e43294c8ad2b12b446a944cad0f0edc25688652d265a1c1fa5693895a2194ad687cf2c415a46256968f91b6599a670c499092e3382b46c48507725a2e0969228ad131f5446d95aca00f3efc09b90068f874fdc12847bf8d920952383c7c30e0e1efab43c2bd2ba20e343d3821f06095a0e36c9398abbf21a40d283f68eff1dfc4454df3acf648fc6fe8497095a219422d8d2901ba577c4d396871cd60edc1fa83f31be60a2c4a6897b06560c9c3dc84732d062332b43c45b10ca37f469495df134e125c25684b72d06233aaefc0dd092e12b44a489791be6577ab42c6a92cc55a0e46a84d8ad03074c096567f91aa233ab3ec7b9065959ee432924eabe316acaf89160a8a31fd401993e928a159e618b87b6a9975524a655677a442042c1ab86b704d559d606e8f90ace70a7c1f856718f722314194966f85160fca6f9c179034a095412886c901ba37cab36cde12b8e3982aefc8d307ee1ee4aef560390de580ab35c487069559a60d083f0accf1f4c468566580ea01f411a4229845223cab31c7ab117d598618a8490acbb1b743f8965cacbf0a2c1fb565d8262537ab0ec2892c39596e0ee959eacb3040c138565786261242b2ac4a9054a219c1f94357848648844bf83571331594e36c94dea8530764a14565180ea02fab27c0ff04c149369268958ac9b20c441687a707454c660e9942e825b04b498c564ba44609a2b24c6910bfa4cd2b23c4c104d54fa609793e8ac8b1a6411d5629825658a2151c2a303420fdab21d1ad211e10148eb41a7834e5392b20c10b098257d2b1fc97b129958f604182ceac7706540d38032ac73492c26c563783b6567ab1ad22309b157fe3d4838d2bfd58ce7db863aac63488c135562f897212ec6a1562d83ce23cab15c0d529951fbe34b87eeaa6b0fd41f9953509210ad691782b498b332ac0e68c58ac53049401956278b2e16742ca562591e649240fc5623992239940e28d52908f0eec423562187e60fd402c82aaac3f08644a1c943135931ce6f0843518e558761dc803286af0d5c2058264ac3706540194113a4a6044c2485619897612dc6a9561780aa3feab0ad24b08cd584e09e8f90ac230eec248560f9432258ab06d54b209941a691184d487b712a41ed9068ac17445c2d0825eac13097c2d090c6ac0f01e4165560581a20c62b01c50f0d4218eab00c1ab04c149d6350850f24e957fe15e80b9060957f62ff8632abf70c4c3db55f98d3e5782afbd23127e552de35094b6abeb1b4413555f38bb64402af8c5db0b5157be25780ff069157b62658490abd706ec11b4fb380aa3eca9d0c4ab274157a60e695e78da209a2af2c1a50c75578e9da8e9cabc3143c31d4347868e0d2c18783aaabbf0a2c19555dd9102221439a55db86b625fc4d255998fd21fb439a558f8db217123f7c5290cd11fae3f587ef0e69073e03781ce8bab14f42ea42d185ae0b42ac6c0452b3156162c5958cab07151cac1554f80d6553aaa6c7692a9953d612394f4aa5b0194a96552f8a9a54baa92c0412a49463e2ab918ea79301b49e449fd8a8e27f24ecc54713b10d7616d835ca0df01ac8374fa58a823e92992c01926493c2e4348f0aaa635554ac755178e7654c2a5fc7492b09148e0338522a94f1814a5f5427894e529aa11c6d12a2d4e9e2589426a28b12749d3400b806e002a8a1c4a9284527ce2b189f2852301141484fef8ea2450a490c041228909160248fee82e305c44904169848a05a24cec4f91339166e27c859aa6df080c9b755cd8daa5732ad8c6a32b6156b625695acab2b01ecaca55d98092451240ac77f1029551e1709546a33f01cc8cf52c98ef64b229c2c559270906f602381bca91f0884a47533b80ee4cea19bc2e9066d45960429164867b014c19e49f180e227c2aebc4c7282549561239254ab8b129412e559f8dba5712acbc7592b3d0f7e1ef9596aaab13fcaaa4fb780ba3eda988c2f326214e660439398a63f017498f55d5848e12cc46987d90f921b0c3018734aba7131ca7e528b89b6097c066928a9e170edc0d58f0aaba30af498b55cf9102221443655cd8bba1712ae5c49709a957265059530ab8f1b24a6e55c5899a04c413c5479a8f2169aae1c0f5297957060e19212ab7f1b3436386eaab7b07bca4d44ef89de09a2addc4ab04b94cde064803f266d56e636881c504d156de33b86eea4f3238c93c55b58dba56ce0909228a6a713249a955b18d7a50d64349434ab5f076c2658422ab5b219446653f1894e131ca53437b86ee0dec06693f0a74b12a49d283f2ab4b56942e255ab80b6))) (q (ReplayFast.packedGroup 6 0xf025bfc04d035d2db625f95e895331a8c45c4457929209521afc1cd0da2104ca188268854349941ec41c98036008c05d410786920d1402a902e819f041c22284ad0392033c08384c9076e091c24894b32712494c91f93a108ae574415e84252e3a21941f982a1110e22044428a99255a0d7c8c84a99910e577444b8bb315322e9433990c88393041c22280cf020e13241db84ad0392115cae882bd084a513443283f507e60a0c150829f24ee5d0c3e495dd112e214628084fd0c65208e1c4921e88af59ec08383b7057f2194ba441c9826a59ec06784ad020e0edc26484570392289cae896691be6077c0ea8b7f16fa0afc0198eaf2cc1072609a967b019e12b408383b70992115c42b967b039204d41d68df3057e3e4222bc45702025d14126917c88af015402983f08393236c0e480cf020e59ec94283b7095a2194222969307ea0fccae8829f24ed0726067967b020e110c46d9686820f033c93f8865020e4964256967b026a234c46781c908ae116441196f51f21115eb3d810724b25bd47c942bf9bd6037468741c9895a233c46a88d30f7259eca52810724b221442178c7326f23384b0c8d052d3245b406e89a706562524145940104a1041e15f94b3032a542c42884ad019e59ec43294d111a6235407687d90f9216849bc9619020e37845b58b6d1922354cb97803328a226949569221108e56e47324107a6f2586425682bf10ca234c2d185a129a2236c46a845708b221446cd846721b6435c4d292211ae6430442884ad1d42173c0838dfb04c9041e27a8105020e04ec79982eb2d36425c828827d009257640e49466a6f352947414dfb838632c26cdc43519610afe09a967b2e8e115c06a94a510a212b4067886508b2234c467951726f21f643e485a10b462354080931b004200a4015824d03e6366c6fd96110e6a0afcb39837e9bf71ee424284b506d60fcc14582ed22da0cac6398dfb21b6438c40190dea2db25e44d396991d05366e22c813521a2430486390c31faa413c3a3813b00d23cc405e853b0f56432cabd90ad057e0b64b5a873488af5294428967b026a115c25683c310ca534446988db2ada0eb46cd909521a222c444c87492192434c41c884f145628cc966890122da3cc401d829688af04d4b3d88512e2a529425683c310ca531c46983ad2ada3cc422b9094a94b033c2628856a4f3060c78c4391898a0e4493c4857895a1154a524851ae9e5b82384c8570e122142ba7c0cf2e9b1314a13517dacc245f2ba5c49706515606ac083f8ae9312b4b7c88d2aab30fd402c83f2a2fb55648be5747805a007c0805745a6f204041268490acd30a7cb345743895a21bc46957418096568a6cdcd9b075a4302b9fc5a10b85537e3f894deae7b14bc2cb573b862a03b40695739896e1352b9bc7530e9e0fdab4fc5290db25a7ab9ac1c7038635b2a4cd49906f15cce34685fd2e63143c31a48e783d6239ab96c31501a55c7e143828506ed59ce3f987f50e6959be2fe868d0a1e18caa9fc1eb03ca00caa8bc05300aa0fda9bcc48b062a0404029967288af00ec46990d10b4616843a490c3218e1554a9f8296819f033c22c845699a31f4cad34457acde59ec09a83a308ae49646688f9088af59ec06781352cde0e8c22b886521a20f0ca2688b1113222bc86490d3219620e439d884f145628b49668a0b22da3cc42b19516a2db030cb62853b00be01ec9bc90c49af303448b64cd19af203746685715ad8a012c010810088af033c6f984571b4559be22a80cea997532cb9741a78956069aa9ac94929b90ebe30286c2819f59ecb969715075e5c7c46a84ab026a219446d88d3075238a491f93a124b23b3c8608ecb01aa033ca9a96ff18e60c2c74184972e5e59bc4d34c7398e637aaa9ac3b7099654d2b90c3b72e415a2e36e92472d155c5609a83af2e5a496406a967b2e3e23542558e292dee5c54185973107523a0c43284972e5e269c7678ecb2cdd5cc646d971eae5f125c26c572d91be5c7ab95c6d90b8d5ca64ab972785ca0862b0dd3a10956091c91f9255264a586c70d56a389965a8ab83c8692e0d45f6b93917d07e113862708fd4ae4f0fc43ae83f4ae4b1da43c8572389961092b90c4cb2e195a3636e968cade702140fc47e98bbe17143f496f2abdb0edcaf6566f92f259bc47b571f875e5c7643294d0ae370864b8cc17929655c361f9849105160c24194570783565c3ab7cc3f30eb25882496c0cf09210ebe69484ad10ca0904b8b8e292e2a127c06e830b2e1a5be41d788d30f720cb44be897b120e53743589707097224b2b8bc8df289b12b4a2648e391c6599ab1fd63f06595c56b3d8dfcae2701f40f9570d893e251c4bb82512e1a0c9ab7cc49f07e60fd414581792df15c461858326acdf0ebcb378326ae1f1a3c91356f9adf20942b86c1792cbd5c2e2d485a52e13015c98d5707875e0edc4cc84bd1cad5c16986801726355c0e2e78144ae031b74a6f56ff897a39aab7ec6dd246d59deb3b8e6a8bcb179404c56fb8f4e20d2b7cd63f064d5bde2608d72adeb34a406e8dfcade7177c2e287ed0e6a21b43ad85a4ade308f4119869b03f95bbe9d390d4addb492c26b56eb8bf613be36884eeadcb1b24b7256e983b24f126cdcd9b1b455b9e36484992dcb060c12a56e383be239ab70cdf31d055b7e0c194ceadbb007c01881b0adb7) (q (ReplayFast.packedGroup 6 0x220c43656e9825a5ba401956e1830a533aa44c30b093623da0b1c4a502c540f63eb95ee925b24b4a448e829d97118c259903d0f323b2c3cf96b5917a088ca59569b889e5742b3bd3a70751522613293072911545e0bc83d8a91351ac3dc84b3019e1eeca44951724b203546fe8e511c5235cc24d830b28e659dc4bb56998f3e028c1628302ad2710cc1ec56878d2e498ab36d4b32a1606d2496c265072a3a0a1efc44f0f3e0b0c18282ff009e0aba1cad46b29a212cc12384c72db64964a5984ed088e0f7c1c48395125959a64bc88f707960ca2b30c45f09d558be36e824724a64954924968aab5312c4ad45619886e58548a255e991fa430aaf1c43120d1492e258849093d710c44f542a1893a0a846f9497d82163ae2209c02b004a04ca147c43308250996147897d1b82492c74180cf1ca234a4af48947244209947358fbd0862578a132ce8307020c3c15e9353089e49fc0818d7309760992af4c4b1019e39446f995e91d31578e0678e51093a4fda132c26b04ca1b440dd95e2a49725f4147924b1b81584625887dd020e493aaf4c7dd09e14eee9dd82fcaaff06ecacf556d8f56509634f957ea49713142518381260525f66e0897d051e50947148e831a52033c72896f72495510e2619442a84b0a3c1ca845f2849543e431924e9da757c41a54d1d830a34724beced3051e033c6948e291ca23a0c4be924b893212c43ee95a909e2235474c84d9249637caa7cc4372dda4512a07c283050a0bfa9c4c69b110e22f2769ced31b81499646f844b09d10a860c582a09da70a3c1ca84c709464c0a759c3bd084d35e63dc880c851f0a3c6fe4d538fa6232a3d1c4a711be1eea147cd291b820a3c7598ed31af23a0c06e849f11aa586426c89a7129209440bc94dd0d5a571c4d292210f46118c6a98d7316da09a40dd82370d461a6c7494d539aa659b49328268a6bf218cb874ca389ee328a7dec4b71cd53b4e6bc828f1d663b4c06e849f11aa113c9af8fbd1ae612ec26c89a5134e48844a495c729ba0944356817904d23a64932c1bb24c94d7e0678e509f7b51dc7de4ed39d663a0a147cdc1051e34a2732c54d0eea48f26cdc4fd2e8e53e2147c28f1d6635e43d180cf08c639ac7288d731d0612dc2188ed32b9626944d3922112922db4ae38e9d1ff23a623d1c0dd093e033c7358e511d0632c425b8d9b0f452a661e7909c8f470604ae5924b04a11d763e98e64851f3acc14780cf1ca204d406e844f019e43047c894770f46404c1e883cd21a21d7484a44d385fe4d7c182428f819e394475980dd051e04d47d180cf271251dc3d1940f20510a3e6bc828f1d66037424f844f271251dc26989551292571c12881791531134e7418bc7178635cc269903d0376078c13494a58da23a72a3bce83086e32c29c4c44f026a033c7c98fbd0f4640540c58a99a7123a6246cc86315311e8eba3844f00a60404014802b036e218c46c86a311961e8c45c87c92bb93ef609a80cf1f79503e1e883cd226e1d74855538991b21a8c17c823ca07b113c81e95d0a4cb1a8c11b4fbd9f7a32c275fc8491d7d40f6a5c847f1d9722143cc4eb391be3aca3aec75d00aa0aba759c28f094e1eec6e04d79a4fe0a3a3ddc4c528ed1a26164837e851f37f41478e28878f1f6443088ca851f34a434487bb078e033c1478e50878f04d41d483c71a511e6646888cf0f921f643cc43c7826a3b3c765830b019e03747c897051faa042c6a68d5d2c5e52944d395cb24ca0f1a3ddc4a711c61eea523c4c3088e13a23ddcd29019e1eec7284925858610a23ddce290616037434496f71d6624944aa8d731d42042cb2087bb02823a743ef85c90b9e5b0474746899bfa1a2469449818fa65c2a344c6891c5123664318d788d13033c3448e509187218c46547bb86163acc4c046898d12543c147c97d1d060c2c75989a701ba127c12087f909aa13641e3894d24ca25ec4618327065a236414787bb148d3ef60c093889d7f1ee44654eb381ba2524a5286b129b90f1e06e849f0482537412886b1078d1a260678e512a1e1a246948e2912fa0c2c06e842f09363acca6e82510d620604a528cb1134e572c2318da29d6725f42178949134e40f2483c47d24511a26694868911aa38a406e849b061625f475994dd0d6252944834eb392fa2524483c9a709b23a0a344cd291c520374120813507520c2c4be89070d123afc75992651f791a264be830b01ba090424d94dd04a21ac4a5289a7281e0f1e1e683c70d120c9aa07c97d207b572c7414ebf81ba090424d80cf026a25344a4897b134e0cb419387b91196218c8ba8ebf03160f34ae58e789d7f40f475f9264a2eb014ca079174a4cb126c932497d89723a0a483c30b01ba126c46888cf0f720cb44be89072b8e218c74c550faa1e3702a8bd6ff1c51543e22f88df094e5b6aa52c49f048225244bc88f704a20f261e48326a8cf488c5b64ca380e6328c8cf54518f560c12a18c6a30c6550469a9848b2ba15006b93894aa72310c473553899f2640549bcc053282135e635188be86e30dc46bc5265928e25344cc897b24c94d7e02794c0a4cb11e41e28326a43f024410b517d883a0dd28b6c753055940be44381e3276a41acb684dfb83c61b649af49eb9bf627aa732c7f1272137eea8784d49be71274364818b04a934164a489a718e712dc26b417582ea) (ReplayFast.packedGroup 6 0x2254c0e908f0416190c00283fd1376590a002c895111e2274c01981f211e4824c0980711e1e10e44c98991253e48bc49b89ef03a246b40028ffd228e4272c0fc3c3055a475ac0ed8030ef2177c3d6561785da585ac0dc03b012d606619c8fb6b02f08243218684ac2f0ce4b0b58158c7a4bba7e3c58b1f8d4bbe3ba92eeb027225444e90e89f8f0be47e35811a3d214fc8fb580f87fa26ea8e9d1d323e245fc84591a9041610141e78438b01b214c3879032b01701243069809879e5ff48a352eba5d60a5ac03ca2f0e116016b1c9214b00722541e34f47a3f64ce49dc9091080a46ba7a2cf450a7e3d1aaabc0212aad0a6614c850ca3af427490483cf23ad60069cc88872771506e306941aafff150c10391fb26724242bfed2eb0e115fee4f186e8aff3462c29f917eafef1b1436694cf27fa1ba2b16c4c72c595fd60e184bf065d489e47288ce8d171a2c91357f3a71609a2bf8d145271656e29eac4a727a95fbe2f192c2afdb10bc45d53f5876e110c9fa57eb91be527abf4c8652f715f9e406890513f55f963638bee91c7129c47143df91be0f7abf1c7d32fc3236c46157df8d3e1e742c757dd91b656a2bedc7c90f6d21ae3ec886b11a55f6624e8254aeeb5dd42e1568588c65a12b01c1a52c0557fe22695feaa5f00eca975325848e4c92b7fc4b12dfd5d060a89740ae5b1294b6d531983264c62785c4ab1e1552fe02294beaa1b1274a86571f82525cb2b3cc7f32cf14d2601d909c92d701cc4b5450789ea141a1bdd71f06f53eb60368fac927701f449d4e6f89ea4d2264bcaf30cee29da64acc971cde19f464a4c978d0219ec64b57d78cae5e7ab66d2b326725b32beac4b9096e3832be9d7d30d0219f46d457d398ca19ec63157d19eba154c7ba55b187e6452c1f8553d893e095a9d6c1e327590a960d288692b6254f41525633834a21a4b1995deaf9f2524bd057cd8d9e34d2be5c47d084d2e3ebe38b930cde2e3abe4c6a90d3614e2aefc45b2bbd5f1e33a867b174140360c8900caf8b1b3c3668d70aef7042cbbd57c38d9e2feabd9c4bb2b71591e08596468ccb1b64332579f810a14e2010c021002e0402bbad58f0a7130d62b08bfe97b32f645ea867718694e96bcf9774854b12a41a293a507ea0a94bd947c78f8e36a43378daa8f8f19ec33a8db286271cd418987c6af8347e4bd157bf89323f2abd1cf5d2f463dd2bdec49f04a95eee93f83a2af7312b446957b79cea19ec73e57b5890a11f41f957b387765662bd8c6ef2f5f23e4233434585060d12bd6c6a90b2d2f663408bd8ac0312acb004d518c023542bd5c09104355ea62ad91e4abdb0924af65775aeea2f521a1c34329995e9eb1d84daaf43126412b51f9af4247ac2a191f8868b0a1c1a257a5af423d74bd1c5411ec95e862a7855b23bd5bd627f87852dea14e2bcfc6810cf62f5a7d2c0671f492f6633a8bd8a01b1814806579d8e9e1d4c1f9429f853e016c1fb579b9a4219f46284e778cfa388a64ccc99192e19dc73b4c998cfa19bc64c57998986131493e485f895a217c46956bb87720eecb5d5797895658741fa83f3050658eabcac3a102bd5e4e141828506055e2e141978aaf231b3c4848266af1f03cc0194d5187723542806c3b920195e3625d84d88033006400b8132af170a1417e4f97a12e0c948704f7f9efe5e2c7cb81371e715e2e09c813b1e295e2603d804f017d5e1e4a982689eff3f747bf813d1e2d0cbe367832f04d15e1625d96309847377461194f319fd5e0e36686eaaaf701bcabd5613a18e584c798578181021e1476685390cb64f6abbfc0f504bd5df636784bb0dda254c135577b89825482bbcc76f1409538e36784bb29c55dde4d186eeaeeb19f461957738d9a1922bb8cdf327162db2bb7c12129fd5db60118017036d5dae0909500aed303dcbb3c5e10b515d962e286c30bfe59cabb1c4cb2b695d8625d8d72aebf1304adc5757aeae3702baec2c90fea0de2badc4a708915d5e22f9756ab671b7426395b2aeaf5d5c06257599092233ababc265073e3102a8bc8492a2d588e0ef82c70851316662c9622a06f00f481b52ad88264ab439a5755889e0af4a1593528eb31d64157575381064a4aba8c79f11795cd601d8e64ae275c9cb894c59ae6a3162ba7c8a706055d160cd826093d712dc4f54fd59f223cc409b8fd4ae4f00a40118132a5a3491c96852ada55a00b409957158b7a16dc2c756ff8fb62184466435f876212fc1af56b5a966063cb8a9500ad43040ca80567783365d12b27c6dd2d4158b636d962c84cb09946e054a9895e593aa45d3a702c551de2638efc9a3b060468e5359a95213aa932d35929162332765c4a709864992496c3b105410f7e2539474861b12541ec40d9861a03641964265925a134413280cf1ca22f1c5e19677085e51dc2188e6b29a251ac430885907be1f2c39a95dd0f3e0b0cb5a842887bf12cca68886117862f1c26880cf026a3b2c1d483de9d972f0c5e38ecaacef24b413296772b5212cca688849019e394424a8bc3178e5bfc43083df87be1e62b3bd4d11092033c72884952cee5bfe7de96ff1cd559de09a80cf2cee12cca3a8bc3178e3b2cb93567789a259daba2c0fb04b55c9ea59966d02d65c661de969aae2b542cb14570b83de567ab7fc3b109aa269c4c3971907b15bd643f96f4adef21fc3018662adeb))))) (q (q (q (ReplayFast.packedGroup 6 0x320e10589928cb7225444d911f112a196c2a291088cb72f44002888f11362254585865b19063c3c7888f010abe0bcc7564c83912a226c4478bd11616196c0028c83232a0bb48e64c83912a226c4478bd11616196c0028c830abe427417691c69907564c44a889b111e2f44585865b000a3d241768f549327101421c8991132648bc4ff4b0ba41e4824789855f2b263df232dd813112a226c5e8853b267221142029803079e1d2432d84832b26320c28d8609132610e410596b29327264c4c88a2d245e6032422d08f21223b142af95931e55196e3bc888f113a600c29d800505620a2cc098845080a196a422c29f07ee5ed41f996cd0a36189c24688450d86197c445465bb02614ecc01889b112a196c9728c8328ea146a37dcb0b0472321c2e58c848cb7604c1e78bd1000a1e9c29d9803111e226c44a88870cb6197c71886fb2b26320c28d931d0c6d320e01a805b16164aba37dcf0f0df6172c7174bd19c5a2f4429d9339000a604c44e888f0ef2226c44a8d8d1e263b14788820b190654c47818ec11d5a0be47664ec1880a00dc9578f052abe3c02641cf111d8a082c78986c1053e016c02882391d8218dc6414d8d8a762f442d687791b1a005c29c8eb78cb61b0a6c6d5311b1938b62cf8005112a38b47dd82e11f7d38b62cf889b112a3f0cc09853b17a24ce47c5820b1d6e223c7e282b1080a363401a805d255e3ee26c6c5ad2672600c44e888f0ef2226c28d859d263a5c3c95a80250b5e4b425e8c59f000a22545e882f91f7e2f4400282f3112a363402090aa9b1b600c29d8bd100a2146c44a888f3026363489b86093011363600282f3112a42aa5e8cbd1112a226c88f854d22111c3e387885297a322547a142a5a5524e0a002c8951136604c00282a500b60144447889d00ba015c00b87790a7636347f78bd11eaa470c2a691cc97a3600c3bc87ad112a226cc098b0b113a4ce42d88fc1047217b48038bd09b1b2c2c1fb853b1b0e147499c85390472221c62e8c5f23ae3d1c2af8f7d079e3d226c3cd871b1a47ec2a492069b1b15342af91f69b0f3ddc7b985451ed92c2e5858f7704223c9a585c213041a411a152c0050a76604c44e888f113622545858f7b009a013c82192e53002221c29d904326720fdc31d82a51b0e38b46c6917e9c5b14ec2a8920f208e46547a383cf0c2638b26c3d1d72c86361a821c2a523ee478c2a891fa9617600c3bc853b0f5a226c44a882b161660048c54b0b800a2c2cc0187790a761eb4415804f113600d444a9043231541061e683cf2091363631d91ed23e241041e786111b19462e8e691c30a7e46fa821d8030ef21eb44159813111e225499c85ed018607fc8e791a722ba55848434b0bb0061de429d87ad1056226c44a9042800b600c3bc853b0f5a225444d800516163dec41590439f8246fc804c55923993f06c0187790f5a20ac7e04f7b9ef63d847bb85511ee53dee7bd855f0ab247a27bdd1ed0aaa481a585c89511361de4447980330260014585853b0f5a3dec7bb920f23f654c499c91af2122081c2029043201217242d491cd3032465401d92aea08720848e64f7b8a76600c44a889b0ef2604c0028b0b1ef6157c1099009a012600c3bc87ad112a177c8e35009b0061de43d69813113a223c44a8fef104247dc90485a9267254c4c0c964326924abc84e4f7bb0061de43d69813111e22547be8f6d2a624ce47a68f2b041601bc2028fc11fde44fc40d85a91ef660643b78f49079e10e494b93f29f8322547aa4b0b8a761eb40ae8b0b0a8a15347b98fef1ea92c2e7bb85490bbe481a0aec15d1eee150c8f6415d8a7e15347b0400591362254002815d223e14fc87c42a5854a47b429e9206854b14742a2981085275fe48ca415d800a226c44a815d22125654152415d800a600c3bc889b112a05748f191fb0aa260447e391c282bb3bfcc01853b111e2254149978102b90a9688f90f90aa2445a0aec2930ef214ec3d685ed02b90a4e29d913f11950016c0187790a761eb4c09889d112a001414982a50bea3f04585807b0b522084b7a802b018a58ca7e0c7d72ed12c2e44a888f2402600c3bc87ad054a17d428d84fd30264c448c583cf0e923f040208609228e25945178853106e2c2caef80c1004a21b42d44b0b960e35dc436832523fd0a96c01851b3026223c44a8eff292a39740619651235640249008fc100be01dc0ff908d080a0a949888b0a854b604c202827f112a3f04c01888f03fe480415282ad1617462c02092ae854b07fc30483c3095206949fa90431616059499b4293800a14ecc01851b0ef21eb444e88950b3e168c149918b262245b4c0c80f71062030cb2882a4852714ec00285a33026223c44a9335063603dc77f94951cba030c8d5920123fe01dc0ff8741079e4234149840520f14cd629d80050b3e600c28d888f1136607477f80c32ca2555ca199334b03b604c44e889502a203a406291092c67600c28d84fd111e226c03d92e50182221cb8792892c662c245868431160d462e78095932315001644a8005303a15142cf9116b03b226c44a911e800b14ecc0187790f5a226c44a8005303a607c41085a8b03f225444d8005239960767e391cc800b14ec2a2981d00094b4631b970f0d7a17fc96887b70916121c211888ab03b600c3bc87ad112a01dc72e85f5222d0016c09889d0ef2) (ReplayFast.packedGroup 6 0x147b58839080e214c7a582db1e892ece27f853f0aae3d9c20c853b0e4e13f4aaf980b1e8919c6be38bb30ce22e92755c4ff0a023e12754c6d909fe14049d786629d4f13f479a4a6784ca299a37bceab1d5214fc2a684fd08323a9c37b51059eb243d62ab8f669d533aac20c84ff21ea3aa437b50f59d56418627e84ff0ab243aa7b2c4ff09fa3d7687790fd0a863cea755ceab1dba1bde37b93e69e13218c4284edd89fe13f476e8f5d1eca14f47b74edd89fe13f476e85490aaa477a76ec4ff09fa47942a191f29d5713fc27e8f091d5528f63d2858e92e3133491448278daa54ea279c4ff09fa13cc41392f51dba14f49004827904e13cc28086f712e21bd4361497189fe497400891668def140437b86c2904f13cc27f91091b1a14fc900911e89e728f427f84fd21f243ac76c8545241243ba008c53b0e4e1c7c27f8971002243ec88488270f5a228400288ad115e441488390fd21b220e42ac8f3705e6426c1e78852802325c429d87270e3e13cc013801f0a8614fc87a9117223e3d0c00288a7116644e489b90e90e8e20e49188819103e02fc060934b226644b40a681ff20c23fa403484090c8e0042918d0e905e60b9c85590bf2da601249c19231228d43d64b8853f0a8614ec393871f000a228445688af22163cec88d911d21ba209c3b887ad05e60b9c84f90b7009201cc20395f7228d25c629d87270e3e13fc27e90f921d643b441387ad1142001445688af21ea43dc87790d710721dc42a68f3505ce42c4039840712e24fca92ec5510a7a43f27b1c4ff09fa3d8c875854721e13d8e29e855321fd363627f84fd21f214f488449d7830640724b8c97113ae363220cc41909fe13f47b152278ab65b3a7b1cf631eb215147ad4f638aa214fc7b144198ab21062900d2011dc2482488b4bb98bce2ee2907c4ff09fa1eac05c8594947b483c51e84fd0dee3b64923520f89fa43b2904c6f5248d2ee627f86dd1771481e4a589dd0c2d2ee609085c097431bac54ac6cd177d29869038ba1177219f42e88a611529481e337867717522a4c2e88a61816a2982900c6f91df21bcc9234a3d89fa43e220cc4ff09fa157c2a691dc85f728f42a982fa882b106420a48538e9201249758852a3ff06140c08ccca3ef01e49e751f1826e024a8f6c0610276158404b51c780c6471a215d22f259a10ac9f951e9900a36ba8ebc06700764b7a8e9c73f0f25471e01d82070131470e0648137279146be30981bd07a249ca8d6c6d70dfd46ae43793f4a35312949454a218e8628828b3d1672232442c2a390fca32b415c82a86e520c13f7e7ef8fdd0dca3fa2829d19520a6191488351958c86190482f518ba316405c3069024a317184430790f4a2ff0594967517d8d4618ea8b5c8631ddd459e8b3910d0a9643ea8b3c55d0a8a43fa4dac9b52bb145262c287510ed54246024850aa11f08c4060508d80ee55ba5e8c06517a1422e969925d257941ce2b981572f11175603681390ba9412603693ee93d3082c4f4504787fa18f4ac4504394124b34291c7670a4540260338039041a0262803c9b503793f160398a429f8722ac2754fc180b245227dfc589045a3eee0ab80c29f7326cc966852290331ddc40c481f903e1eb27c5c975057519569dc865527313df603182071e093dee01e92c69eef4f0c04c4f7380b2459a7aaca0b0f2d06fe0df843a9e9b01f49554f49a0e64faa7a3c69f03690f86032813707c13cae9b392ee9e4f50241d44f138e7248ea788c05d2a653c3e01b813d012d3c162ad916a9e071ce4a944f018e761e42762c8830cc53b0610886849d5b129c9134e3180f2013c16c80be9c5b1cf42a0932290a718343a388529b1b19043b8887a9b0f01c4323852686771d4c176833b0551321e3ff87af064a1ef2641c4e528312f463b4940c96170134ab849919ff24e624b0c48b22f922760c194012dc9211605997948ef312e426c846b06b51bee25d86cf1f951a2e256944e853f1b5c26388f28533070c82684332e510a4e3a58298813b01dc02693b2800b2254002809d05260b9c85f4293912a226c14f809d000a0a4c34582e1235e15647a6468b800a225414f809d11360a4c8048f428cb74a7c8a34293a3520b848df415d92c2451a04ec895053e43e444a889b111e604c002829f113a02740ae853b0a7e0a4c99c91088527225444d888f3026001414f889d013a05742ac865b05260bcc7a1465b912a226c4479813000a0a7c44e809d02ba15647be82f9239d0a4e44a889b111e604c002829f113a02740ae853f0c1a196c149908d079e320a32dc8951136223cc098005053e227404e815d0c1a156432d83cf19063cac17c90868cb7225444d888f3026001414f889d013a3c0484e8f490b5a3adc972415d8a761de48f6920f240e196c0ae8f7723f600f4bff93392122101480492af2abe465232dc2f92399027629d85c91ef6410c17982f905ce4b9499c863d0cb647342a891f122fe474c8458991080a01bc1058937013a4aba32dd1a90aa246ba14fc0050f4e604c44e888f113622545e8865b053e46bc17091cc853f321c29d85450abe1a2c58586fb26722114105829e8df70bcc16d8f4c8d17361c17391aa853f0a7c1738f032b250a7e2af853b1e9a3d249cc9531079e0a7c02d86fb1e4e08e43459304990f46b417091c68cb72f4444a865b222d)) (q (ReplayFast.packedGroup 6 0x2af46c3953d15a5361e7e18946805b129c27f802709fa237ca68802d0f765b142c888a70b2529765cd88e30e4e1c7c20c8a5d21da49ac3d64a5d9b0e106447186f5178e4eb452e84a52a5647d26c3c419004e361c9d693bd28fd49ae456935a9b0f043c393802709fa361c2d351df828e170a882c4c524d53f0e910910515491bd608784ff286e3f0c37a86f90b7d46562a385611eb13f0e08788271d5a129ca1b86f3248e12247e1510595fe508c5df5055823e56f27bcd6972cd93db63368f089ec323548ef4f45958e54325d9c6e913ee25245b4410f821e177c5d9810e96d32da45d846439ec2190c7b64971823e25c2555c4fd2209208e25d972e8c8715047bc462fa9a218bca59442189721362087cbcd0e4e1cb43fb842109fe208c55581350e4e1cb43fb8421021e19b43ef84fd178e174432193af0b4a1ee458988d529422a4a589d7e70ddd190e5e387270e5a1fdc2108643155604d42e88031004e2bfc55293af1e8a1b640fa92f5177d2aae393872d0fee1084321810f0cda13fc018802709fa29bc09185c10b4e1b2c36c86d501aa03d407b8bc7162607d455e8aff177e2b4c5528aab038a1a7cb6e930517612af65e386c714d21a7c8ef8abd115a43b2589c66d0d521a8c5348aab96662b4c5cd849f0b965fec12b48238daa17041b68ecd248d10862ee84208b6713fc27e92bc88432aac393872d0fee16cc08784c50b9213fc013801f09fa176c21088d5094e13ac276924711660e24a938b12884349fc5e3866d0dde27d49108b9b172e2bfc3678b1f08422dd48268b6d154a1a6c5df442190461082555cbc70bc216cc2e4810f09fe13f453785db155622b47a288a3248e493ca93974716662af406e8eae95572a4c5cb8b9a8c8713fc36e81310b81043e39687270fee49fc087864326cd298646f93aa8c8713fc27e85db0b22169c07a8f4529661b6499d8a6f286e2f1c27f8bcd177e174487d910b0c864152087c72d0e4e1fdc20c8b9b24fe50dc5e384ff0062009c27e85010bb616449d78123016a55f436c810f03ea18d453088d5154a2ec48ca867d13ae2aaa530c031004e07d427e84ff0b1e1644a1b8bc7154a4ca4457911f14c2445a9d7c4fd275a1f742d253ad89fa5d1c2d3536788322e6a087c031003e13f428096dd021e06ba273c4a509cd4d263639296a66f5ecc911951ca66b113ca5c50ed9ec613fc27e90ed21f6150488653058306402a97ac1c520a94bae36384990df54b7ebfd8df29d570734b754b9789fa3aac87c4a698d8e1b145604a5d94ba29a42e68b9694bb17442e58a5ca3eb13fc27e91f529b21504968c54f1eb547d627f84fd23ba489c8fa51df8062007c27e850110c6477a967c1030b925df2962c8f909ad366e8e295a91b354af69628ea4a56b19f437489e32dc94aae3638a44a553061414c52978dd2278ca86495392a61ba2939c4c12fe149760c08218805b238c58f8395004e00b4a35947d02661cb439384ff0fee5cfc92c525191221a5c0fa8428a4632194907c8df29a1482643486a32bc947e63ea94c2a3e71f4ca6151e58966599a8efd285035e18e2466c4b10faa23328e4c4b127bd47162fa8bb2a2f337cca168618a20b03d42d3506181ea58027c2c6a9241d3dd6018801f09fa14040db81af10c650c2210c389098a1c7c00f8447057a139c210847f055e109444a82fe9ed72194b1044a1898e215a130c0f504c110fe250843e9ed321947b2c4ad07e93d5e86c8f330a9e437a7a8c8df04c93d3e2f085a49e9713f428086349e8b091c923443f876e10fc1fa4edd876e10fc26184229d5713fc88480110a82449a563c9e30ddd099e0818266955729d456381c515552e4e88d90dd079e427a51ec419172613fc27e86eb0dda17242c88b8f09fe13f42e48a3d14c13aa63678afe97272e4c5c79782976713f4a5d42f385e60ab25d4c38324a12e9657f810b168d1bde263917888332ea45d2841917663aa427f86f70aae43fa754c4fd0a7e152c8784bb38e4e1c7c27e8fc7176614fc8614bb389fe43125d4cba5175213fc29f855121f52ea627f84fd174a43b42a290ea974b2ea488c8419174a0be48644ba9975213f45d94ea78ec63c0a5d4c4ff21f92e9627f90fd003e009c29d8419017e13f45d28ba902ae47242a091bc974b007c013853b083202fc393871f09fa1eb4753853b0e3e1c9c3d6801f004e2e9420c4ea79d4e052c40d97749d4f471429e91bc9b0f051cbba4bb38a8243ba5d4cba923ca15049014ba98a8e14f48f54ba58bda02fa3b8c7711b0d2da65af8ad303165f62549cbcd11ae2e2220ccf650832153483046f789fe13f48754671a3f215342b1855923c11066338841915261bdc4158f52952713fc27e867108322a4c4158f510a7e3d3a549c4ff09fa4414429c53f0a963d7a20cc4191db90a4e02482928def13fc27e97a28ce33d944298ea70dee13fc29f85571ece223c4318eab0ce1214e37b88530c7a3d94428867094cf0e2c091975490a72efc27f85011f0a1bdc4298edd09fa13fcbd28f75112a001454985e114cd2a4e5e688d71712129c46748538dee13f428088530c6619c2429c4ff1d4e14fc7b484fd0a0218cc38f87270a7613fc753853f0aae3d9c3d6860d0dee2ea45d286811526118c9d68f5716d2214c5bd8bb31d51214e27f853f0aae3d9c27e88d70862) (q (ReplayFast.packedGroup 6 0x573a839c01125cd3f36008959c9f870044aea47eb80221faa7c0c0112bb9079e00881e69edb00449444f6380225442436c01110d93d86008918081cf0044073493b802224ea7a5c01125f52176008885c8e6b004439a4033802200ca784c76900ca1cfc01d8f0927e63d2c04c84331f02461a7a5c73f22a13c263b4873f28053c0e032919b16bd05360a696508cd701ec2b685391ff219aa387c73b0e1e2ba2780c13b25b10fa60b582230cae5bcc0429315099645941f4844525653aa602c8fea9ccb020c136841f252136d616a8fcc9b370bac8394d8d8eca3c02179c04f05e535deab28ff29933326479b853f1e6932662ac854d21d50fa6316822307d12f3631692b0978f01c44fe4bbf80f20b7c9e84bb18076018c04c4ba582d6087c02689be97431d8c9508f0297370c946bb4b97886231ca5c4c2131cc92dee03c82e727a12dd649092dd1e1d2da616f903a96bf0194c0d4b3380ca0ae258fc73f05712c2e0a8937495ff52244d34ad385c6423a560c2f51f752aae1e78b4e952700442ee82470daa1b0c54980fb025a2a960b7924908fa136a549c2470b52169cad5825a94eb12ec24c86c72c72095a537c437266d29a60c18252947b16a4ad585a690a317447e5482781924f223e8c01101d25e3a31cc011161600cc07281ae8bc747fc8079025079e40522d9c5b30bc636d433b8db28bc719f43398dba8b673194634866f18cd13fe64c84fe8a03006c99f44ff9cf239fc3398c9a89fb37dc33e8c74883345146f98ca68537110c816410f90ca5332016c27d0e9601243e84027ab52228c9274011805a2f1c0138010803f23548f24011853636342d98aff097600b45e3841914de00445d886c5021e2efc00f866f048e0cbca718b7b039a2e945008b75135e208c26c8b33092a490c5af410f805a2f1c6c6810f09fe1b64b6092cf0b8d004614d8d8d0b662bfc25d802d178e004427e8501296e1a842f18ad288330a6c2d9802d147a2f1a14dc02d178e00445cd84190cda1a8c5d886c516f627dc5008949135e18e4555829a8c7316cc5cd84190cda36340168bc715fe00443518bb10d8a538c5378ba50d36007c5df84bb065e07345ba81bb104e534444b8638904f00442d98aff1736106434d8bbf0cda00b45e38d8d09761a8c5d886c5065e07345ba81bb112218e699a8b1e8bc7363424c84fd0a0260140bc8634803f2f1c5df8bb10cde178c4fb8a01129226bc00f829a8bc72b4c00f8b88853729a46c6801115a62da490a845b095a21940bc83f507ee0edc5ba84b7163e0a6cb978b328b671b741249246806327dc4ed9459296500b6a248010803f23540168d9b1525004600f8011178e009e0168a9323e623546cd40118daa50dc00f88d50022491c38080270b66178c5cd401f803e2f1ca1b9201003e2f1c0878826803f18e4552866d003e29d433e8ba11581007e552866d003e21445cb401f90ca00c400f8bcd036a52ca5e6cf6d15492ee62e897b0954b363431c801114de2a945698247096647cc5e685d10dde27dc5008979135e48442338b75085e10dc5af8b1f10ca5fa41db87b922862ccc24b972f096a5c325d0c031003e3d2c428886f035d2e263638b7b821e13fc37586ef0d9617242df4639805a2e2431c8b7b172f2a9433e8bb096f712641278031003e18e40d8801114de2a945d88ea92dca40a44a488db13ee2f345a3c5d10ddd18e66c686c709fa140478488630cda1a3c31c8ba102f2283e50789f6952b125421b84d69513221c99a44f38db625c2008d4b515a613cc5e38bb9083219b427e8501049e1b1c008868f152a3d845cb86eb114627dc4a48d8d242a05e431c401189e62f1c1278bb9005a13fc018801f09fa06c45a38a8916f6060c80b90190a8214f480f901b002217d45494b4789e62f1c0168b4709e62ee420c8bc70cda2e5c4568f630dde27dc4a492151d532a940c18bb089e72ee427988d527c92ee65dc8bc7286e1a945cd4d8d805a2e225dccbb91b1a2e6a555c5e1155536360168a3d168f47145494a3d89fe043c2f385c30246040cb608fc31b1a3aa451e89f524422d1c57f4a3d8dd619b451e4d8d9b1a29a25dccbb917353f0e34f8f089b1b17cc55548278b92209a5cbcd8d172d3e1608190ce968f09ac2608b46845308a4b6d4f6bab723ad633b94ec805b00b4393c8df2b511c7e46a95a88deb42f489883551fcd00b637a8bc70e4e2b4c75a871f005a17241ef9717154a2ec433e86c7021e13fc5378b3316be29147b592969eeb05e412a4f6b8d96538275ac5e10059361e1c78eca9767127cb724b8f91be56b2273c38909cd297634f8594944f05c42484027804e007c2c480bc91d354d44fb471f8e3e23a4a0b802d104a5faa398cf9d214a0c94894471f88c21c7c52e84a711be1cb69ac80c48e3f1c7c393c02d24b21684bf5471f944e297401685c90dea2f1c087872d0e4e1c7c27f87311f0a237c1ef93f114d24ab42e3944d0d961b645c78bb2957b129c9814a27894e289a52eca5d11be4d8a52ec8df005a511c0aa81570e3e00c401384a724b21124230942727e21214b788f6b1ee900b627f84fd14ba00b455e80b50d52164255ec8e3005a2974a13846111be3e14a55402d96663ad452e8abd155600b255eceb514ba4eb406a810f09fe13f455e91df0b212af637a810f09fe5b049ff85c30206) (ReplayFast.packedGroup 6 0x2c7c23e842303ea1b7436195e10c0d04167c683cf1f25003e15283ed109254ec09a8285003a00941448283017a56bc007903903c62e4c0e58135004a54ec1428289054a007405e95af051a040c1f6800f2072087c0f181050992109414188491726022c58d9529050e0bf417c87a7112a0ddc99785b70e0609943728a9921b50bf6a0788bf0712235409f8929165e2e144d58822851b54ec144828507da0a9409a801d004a02f4ad7800f2072078c08281bb050e0a142648b1b06ea0e2415282f92a760a240128135003a02f4ad783ed109222fc46a8afb165e2e145dd84bb10461b44b254105850621245c9813508260bf4082810b03972bac5798675286e2bd2082cb39167a19d4a1b8b3e801f54ec1428289054a04d400e8025017a56bc1f6872904f60a0c21193170986104c17e8afb0216041459093b50a722cf400783cf051a42bc82890d90396328a007c283212a003c2ef83a885fb3f5c1e78fd0854b0fb4a9d8b1b2a5204d4141828505fa0c0c424801d051200ac3d387ab054a0ea41a784c92ba2109499c8895113617dca6881008bef0a141418f8d1f1e3e4c7cc8f151f2a084cb9a42a5850a0074144828300560ff426184250846225444d9339275612940808f8d1f1e3e4c7cc8f151f2a0f3c10982a487db54ec58d8135050a0a0c1f684c3099217dc17e83030f4e0ea22fbcb1b2a763e7c1f684c3099204d423e82850bee10a4447888d281e599c1d445f78bee04d400e8025017a07fc1fe95292a760fb426584c908fa1ca41448283043e078c1f885390cc22c7c7c98f831f2a3e341e682a4963f007401584db0201198609a8413050a0a0c85790931fa62cd480845f7963654ec7cf83ed0986132c2648135050a00940178f9b0172494409a83ed09861324a9d8b1b07fa132c3d5940f07521fe47cd80b90a76104c14282830bee42bc84990b721723f4c83c87972022282433092cd0ada412485945f7826a0fb426184c92a762c6c1fe84cb0f56503c1d487f91f3614ec20985f70ada2c7c9bd90fe963f1da43cb8a09245e4e0c9f9806b1fb517de1fe8b1b2a760fb426184cb099204d43d5940f075217dc3fc8f9b017214ec2098b1f0ed21e5c504922f27e601ac9308fd8963f0074017828307fa437c88c90a11fc243c4a93806b137e25b404d82b3224a042c4438737992e2bd2330c53b0ff23d5403587370b1e209458f86609eab0a1400e802f0506424c85c90b1137e3d5239bc72905061da49f9922f14121e4c8e987369f370a1414182fd06061ea41d44b1f80d62c7a330c2850506425c84990a11fa2428c0358660966b0f3459a43ed9f3e54ec58d9529026a0a1400e8287051200ac1fe8425084654ac0808eaf09223e4c1418f8d003a22444478f992f263e6c83c8f8307da087c9935079879a4afc1089078aa570a24143824709661242a93d0df223242848788ff7203d3e7e8688135003a00aca948f9f0202549c77684b324a6531ca954b3595ba042c59a553b889e2c6aa93c2472a4d54debc28466aa6b129c929553381725abaa94d529165d54ae26483a8aa53518406e8aceaa4f130c2529252aa472c0406e8aac851f0ec4147435f88620d7aa88c431125940ae437902aa7af0af49594f5990a63d629eac8872ea9289e36c85292af90a7e26386d72d960a7caeb8249094e4f5c47293d509d60ccc51354edaa9609a2a72c7dd2bdd4f8e36b93e2a9c312ecb1a9646862f0c5cbed54cf8cea53362e686eea977071433b832ea78b04849e25469899a5022369c6d328d152dea748142a95719dc37554a18daa1774380544f8d9a4c12273c45f09cd00a60148023259d50c633b95bea85b0374b1f94f68c4b21ac12486dd0d8617fc2e285c1285a4cfc31288d2835312cc0d494e4a85b17142e0933f0b4950a6263962ea7eb533c9fa95b8a84719bc2fd86e927fb4ff430c4129861e03ac09480d2a83318dca9b8632928708744a184d6a81b488490954098dae504c00888f2a80712ecb948268a2f31b240c59178a7eb27744ab53e98aaa2dd29f3c03b00ca556c9f951a5881210148d2507ba10a101c83d536baaa602b284dc0af014a00ca19fc33f094e0eb2825c88703c65b4239bcec70e6e1cf433590988a17010c28546618e724dac52182b9209642a41fe807702d656244b586612135462639e806523123c129efc03d0aaa0194a9153c9819a014c008514f8ab2453a9d9d22908fa097a9d7cb4f03022ae29d6c075028e4ef29b3d61529b94d660c084372c2a0942848c74b0c1e424299fc7b10f021cd299bc061006e47c2994d1151fce04ec7a044dd827e137412b53058d8a1baa981c7a710654bee28980fb0b4d2a4e2ee9301048e1b5435286950d4e2a4c36194130b824f140b984cb2de54bd62fd86cd0c95077e0ea81df0fa1207e36797870dd11d363a6881ea4571e0c1b3841505990046008922aa35300448d452e7802258b296ec0112f4d4b3e008979686270044189485f8022217a95ec0112c394ab6008963aa5430044bb25297802254fa945c0112dd14a260089428a4d70044b6b479980221e62924c0112d69491e00896728fd300443f452438022586a900c0112d6d47fe0089598a3eb0044b6151df80225a028e2c0112d19460600893e8825b00440965151802258a2089c011022543b6008928a86f700441bd508f8022)))) (q (q (ReplayFast.packedGroup 6 0xc0618090d08bc72284452940e86030c04017801d035e404c2f18609050642541ea97fd297d294e84a90d121a643248098749107218441ea92ed297d04161808459095a0412180c01d004a00ac180845910ca4b3a180d4b51506182453d8a53050a0074012828321aa434484a8899115e1d248698301219620e405e884d0a762a1e51695c8950700bcb364a7b805e218cb364a778d9e41324ebc4992dda5b9a412c0dd04a1198633e93048bc719842f18a8e8cc3198459c8b50894746ec1428283210e469c8ae903f00de10141e6804527a64abc8e8888f239d11761419813000a2d3c820915c868b0d1422e847d05120a0c22a948c881f128c207907b20f9103e20791a52341128e8dc91a5210911761a284c708ba209456e84c315aa00bc012944703e629dc26384c315c210cc142845f2342503c83e91b7081e223c8dc445d868a131426184c7050a0094141802b16b62dc45a18a7b1636128c22e89d7026629ac0858fed2002400c2028fcf079a087c7e44a7b868a130c5b88aa1038600bc01284c703e6413a51fd001200a103c7e749d78166128a44ec6cf2c8d209642488df068a11f446748178be2541a1a2c2870512129c1a2460b8aa634ba251c28505064d321ccc2870512128c1a2cecd09210a863ee84b10689072e04d884907320a84305823d0cda1a6c453979303962c54326c5fb22f1182e1cc82630c1629c456481cb0cc219f4453901c8c170a1414186c9031637cc80a90111e32252c4ee860b203a4cc454b8a7b0cf60c0c3d58a8a8c170194424866d114e224430f901f204e156ca3242a181360e6442488ab1152182c0c5842f050a0a0c150901f203a403c8088f1907621cfc2b18b328c17098c04d8849073222ac3058a711592198433e901c8c17118c556845108c610bc15083b116110e661318ab116aa0e6445584191506118c583439984c62d541cc88a7047a2a0c20cc67d13ad0e66bc98b0683f7092426395348137026c0fd83990832118c2f1cb3d1505106604d81fb07321c84142801d05060c0c3d387ab0a362c7c8c584190bc6439430990d68bc7098c14283cd15062ac45aa8b57169e08f411986c90b961a6c0dd8b530d9a17ec37489f513c2193497a8a3f0a8642c220cd0a70c2642621cccb0703162ab20fdc283201e40940fd8a7b160e2ab41e783d31be640544a484511532269cb9c8b0883f70a0c14290111e32403c01d902503f610bc95783cf0606101c5419027113608f20fdd0250506403c131901508c6117c2278a83152e29c41cc8a87150a0f4c6f98a9b11ae341204dc2850cc2404440b86610bc60a14141900f1e32409401d8065083210bc0fd91470606257c44d922f0136409a20cc661204a0a0c80788170bc607fc131901508be113c412867d0c162d545648b7d16d610641e984b727ed209633090150506403c131901d113e22c48139029104a0f4c5ab8b5511ae2d32412c89d162e235c564882516d52c5e565882516dd227655b8b61104b103c44e45e38cc2098c1428283162e2c1c58c8aad2a1a19f44eb894b0bc64044172842f113e22c410c90272052103c46b8b0908962c3240bc66104c61fe459f8399050a0a0c58b8aad0cfa12742f19011204a275c21788b3113e227480f90271b1a4b6c9aa43998ff20a1400e828300561e9c18083a10732040480790111e32409480f8f8300ca1d243b4879114164a7c14a9021104a205c80d915f20452cfe3fc82850506403c8088f19204a00ec3a48297160e4a7c3d38a0b2e4a407a59ec18b14e12ce60c08abe966b0a14012802f051207d4b9181f8963f0a0c79a8f19265a3cfc3098b5095e732647ae4aebaf1a2a9a55cc2850506003c86a90c1215a4254450889521a22d248694a9988c611845864a5f88c6296e059978a94a70a1400e802505064eeca07481589762bea39bc44f0f5622ea131c2630d1b23749f246618306061455846598da20714a014263a86e1a74390801d0d4a146c01786a7036a2374141966d07da098c54593af14b62ae480b8f83201e03749344263a86e1a9c017869d2cda1a9400e8025017a098c39486950a721c8428d81b5050619645418a710316198232cc2830cb20614330c6612032150c80b46619e423c7c78d85411e4622cc4538f1d079e3c9232cca531562024493c4263a86e1a740178695003a1a9c0da86a511ba00941418a8f16a22e2c1318aef053e2ddc21b93e5017a297c048932d11563cca131cb9d151e00940178263038a07d49f28b8b151e007401280bd14be024479445f781225a921f8c5f90c2d0fb600e802b2b5204021bac7a7281d0bf60f193b4854b23749ca428d893a53e20e5c28505060c0c5564105803a00bc144828307e60fc443481b0801f0a24141953b07da212400784ad07e5003e5ad82a507da2124a9d8b1b2a5204d400e802f05060f0c00780b9020a072c14682fd08fa2c7c0da850f27450bf61428289110e1092146c285003a00bc144868d036a2c7c23e84250cb2108a0e5c135050654a4a9d83ed020a0a9458d800f1092007405c83c3050a009401782890bb60bf40e5828d036a098c287863303ea169435e93170852569440a966285fb00ac00e81012966007405c83c3005e3d1a146c01d005604041238283172650dc0e5825924a6132c39b41cb805600740808247050a009401787330512) (q (ReplayFast.packedGroup 6 0x98c25a835b166e0ece1d983451331032e18e80cb081b3c3496543b38506429401d828704a60fb489983b508d625fc0158397096a11f423c846909b2269c4d58949120a0ecc7f2835b06d205245a08b211f3a0c942f1880b12be48bca2b43b38506429412991330056003c1d9840b9f3a0554888803b076a25dc46991291142448c22e856123da4f84aa643b38206022c1299133050642941da802b01aa49640ac85c907650ed63a28749081a44a21a8c31d06a22c041c58b208767032414190a5007601ac129913304f6178c4af896512ce102c51789132246203c8f88a4b159623b4b7388a107660ed442a912e8bc70a5414b912907961036462912e88171da4035895f12ce48bc48993f322d21034205853b0a9e44c482d933922051386143846b0056094c89983971dd63ba414190a504c612d423e8b2909c2231489785e321c62c341c58b37061626641e58459169925de0a885a31e7a4f7c87944e180560a1c1299133072e098c5948b81050611f452d446b8056094c899839705060fb413184b508fa25dc4d28a2508d6138426c8b81165229543dc8a5b8e620554a8c845c94ab3bac7748283214a44cc007912910160cb440688c501aa01042e4912f161a178c87182f51e7a056403285610206466c04b45e385120a0c21783cf07e62d32270c26300561384594849f2efe2ada270c02b2efe0d12235c9a508d61364594830b166e0e2c58643ed8e5e1ca414290bf13da42ea1ccc39915ea4854553439984d61ab4367825515910d1624b8499155d0a863a593de850f094c58d80058542001209fc01d005e04fa131c8df0056094c58d839f21a9094e1cc88d500562a649ad8b1a839712ecaf18b6c827f06dc0e5402b94d6003e131813f0056003c46a91e515b9003e09f800f170907ee21883b10619003e1cc800f23e600aa007c02b243a2cbc0078253005654ac25a84b3027e04d4b9789a524420d1486a81fb050e0da41b585d10bc6295457b4345805654ac25a972f134a488400784b304a649643978729068a0fb41b489ed15f613842e885e314ab2db45b744e1ae5e2694910824715f6484c4d689a3135624a424b80d5028a1bbc37d82090d8a13845b68a8b17751386555825d15090fb60028b1a868b003c129802b2a5604fc2674253805654ac09f8135099a094c143d0d52dde0ea2129c02b2a5629ec52d402b805649fc09f8263068a2b74129802b07320d14142828907da2b2c55385d10d9e138457586fb244a26944d686c5020648844d18abf24261bbc0dd866d050e2b0cadb8b6d14e22acc2289316850f0a1414386d91ff2508424495791dc125f6143828314a9138612984951562125cb3d8aae87db094c1cc83ed14ea2bea1f6c25307320a1c14180d501ba0fb4209c49909761b3c97584d9027258c2129c399027e0d141438283156e2b945c086cf0ba2104ca788b290962094c06a8a5484a704fc1cc86cf068a2e042e88ab729e22ca425886c70dda27dc4a482890506095c129849d02f255a45a64413827e098c1a28adc87db2b642588a5480572b3c00e802f05120a0c01583ed095a21941f983f908b606c21f6c13f068a0e6454c83ed151e2e121f6cb8516b62eb4080c49903166012015c13f068a04d400e802b10c6493c1d481011f220374597439984c62f0a1a2c13519a2236c1f6413f91c60d14a9584c5027e2d0a0fdd259026a582c570413f84c607ec1a2952b178604d426284130e5e1ca43fb925901aa129c142828315f622740858959125204fc86784e10282022c26f93a7119e1724396974f1fbd0d164be8399068a0e2409a801d0056040425384c524a6548c7574399898a0e0c1cc497d84c62f0c0fd8afb03f625f45a1813508262274085895512922b3ca7b84e12b522cba4bec8df094e494c09a81fb0826007401283ed09da13acac38ea505ea2c0c4be8ad4960f1264c024ae1a8d60fb256ec8d51532099255cc49729c12ab6a8c88d0955739b45708b650ba21b3c54dc6c50dd92a665e488d717092a5e363921a951f12e45a14a8b9ff22eb2541c49926b1098e345826294f754ac2638b85179229ec35886b30d8a54ac26584b911aa2dc45418bad16b6218c24a83b1249e136457f8b2e94f71744a9584cb097223541248b71150629ec5ad86cd092a2eec26c89ab135a24a44d186ef1ff22eb433e8aa129fe4964081922c95070a0c43297b508b22c6a53dc5d110a21bb424a8a0116b626bc91f92111541296e2668b4294ab1f741a54a53911a493a2f1c5d10bc61b645da45e38b921712251c89d0216493222ed12922222014891444188a240ba211c66f065d0e5e1cb8b1a881f00bc399928d0daa50dc36185bf0c42193c30343018cea56fa082c44127ad00163908285003a00941448283005604140ff846314b6503cbc587ab06020f0caef851b08ba4b3cbda83f7043e4ef421184a3081e2254c09800522ba473c8df929b2399128e00e802b02022acc52a96751649117614282831142223c8d3915d237647448df84070e96012489d4301820a118ca0787ab2f160a0c2f1830102f2117453d889514a511760ff84a308ba089c45c45e391424352180c10508c6503c3d5828306022254c09800522ba2aac8e74301820a118c52d940f2f160a14809821f0852103c55c8a54820b435408285e3060129ee45888ad281d) (ReplayFast.packedGroup 6 0x16c0b581f90c7a3cac977934507fa27240ff9291122a09b436d8f0f0cc63e842fe833d2c5e06c20fcd0d3044a449418f8f4100761d5c2b591070b024474aa1905f09be2074813816b00ca3bcc47b890b1e1e02647d081ff15c20cf498a81f90996494a47bd0d3044a449418f8f410eae15ac88384df0fcd20768698225224a0c7c7a0911d00ca3d223abc225224a434c18f8f4109be00ec03287511de62ffc587813d1f42015c066851b0066180436186d926fe441c3f3890b12be0264570911d270218ac81394bf2269137e29d85490abe441c88e85bd26fe4d0c9c088b3226218f482f90272ef2439a18fc07502960be472e4225a1a608947d080570292168c8958805063e3d0403a84df0a76157405f911d05ea4d5c81c93ad1686439a26fc07521a6052402b87690e7e1e4c5058a09253e48bc3f391070ada02fc05e82f521ce4afc8198b3e863f08947d090d30292168c89588050ed21cfc0818ef11de63bd4032803b0ac23c24aa68bd121ce282c5048a11069e4a7c9178913132a0a5c9f9809906460c7c1d884bd133623dc8cc898f134e560c14784d5220e06ec10481c7010209d488e84df0ad2194c738422582063bc477a82251e8201942b0813d06db457c78142258ed21cfc8698075029601443ab910700e627f42a3913106da2d242c1911d044a288c8738a391f4e417c813816b12d5089688e910700e61cfc4fe91310a8e172486980b9167a439c112881d0cd2414c89c87030dca36ea5a4c05121a602fc05e82f521ce2cf488e935720724ef45a1d13520be4dbc8134b3d8ed228e47d38b3e8eaf0144869814b00ea1da439f8ef30b7a15b489880bf017a2a6417a912b21ce1d5c59e911d0aba3e9cabd8b3fa04e087c82f4b3da5c24f6a59cc5b1220d2cde2de8fe696673e84597c5a322552cae45990e696531564592c8b322392c862d79114963f16bc8984b19a28e2c5e4539134962b1dd40398ba512da27049f9904725dd2c3693895d89613195c88e4b058ec6200c2a99455141649c439e860b2bb200f48548f4116070bac8694b0180f2013c1684af795ee2bee3b38e2d2726282481392cd14961ecc82f4af78e7a0bd417582df21ce42a485e957b1fee460c82f9027174a282a57acb75206e3e84575d3c9204d2b9603e808120a52b861078209204e4f2482f4add91020efc2134ad98d92062c30c4ad590c6236cbf087cf0f8a233c45a847f0f364bfc39a4acb8bfe1b0a564c86329912b0e25988d2956f146c31086c28de71b0c32986f30d552ace01e855923252ac61e8820d18b92abe00d801703f12aae0b2840904060742553c7770ea60bb49ec4a998e8a0a54b078c8687c30d541f09347233d2a3e6c98cd51b8236fc6368a8baa1a278ca184a85a52e567a53dc499221d29c624c89a5134e48844a49213040a0952537c25922e929ae348902a89cf13142734a69892a29ba52dc6c914d1214e2a6885294ab154c9134961890a25824bec4b112f90bf622882fc949701348464029803600a2524c58d16f5289625691aa85c70b8c8fb49eb84423dca4bbc54720910bce3a982f28f9b1f34afd4963893659a21abc4bd06ad23eeb659624901f01948cd480b84925a2a283c0470a0d1cc625c94ca8dc712ac96e4313a3fe0c4a370c48d2d7518ee24a89ea8bc71a8ca1a450d88a24e22270c289238911e62f08ff9015a093412585350fa200cc235c5190b4d10362f0958e872f0e5c23586e10dc6235436386c5081a11e4259925928d6599c2d08db70c5e442a206c8d52b521b8409a86c70d8a1fe446b83ad1b42332431790c8872f0e5c09a86c70d8a11ac20684e10ff217442868cc9199e3ad4bd9450d8966487492c94b3075a431cb0490cd0b3e234c86191710e864254024850d137a240414b8b05093613c46d08a6f1b651386206839708d61b142708db9243a4e84bf18da51b7a35ec6c8849714dd138636386c508f33334bf18cd2881b1b1c362847909c233342068cd289c3091c7fc8db888f31b641cb81ff026a11ac36386c50ff2174423c8247096648743618ff9075a1814b0497e92cd911e60ff8ccd1ff23b8476685db1f76332c0488ea488d71b14234c3df1b7111764319648881b542436386d91ff2177ca7a8ccb0b9a3b82205c2471ff10fe6259924f0fba03fca549171068d0fb636c94de872f1b141cb8db8876b12ccb05946a872f04d436397e310c60e5c1f686a3076a33521f6c3df2fc6218c92783ad188e12ccb0484f0876b218c259819f09e20ece31d85a304b50e5e2e685d119a631ac93a8dae86b70c3c81e4351abbe3edc9044321a58a1baa13dc4b10fba4f720b3c72f0e520a1c978802b050e094c899839706b63cf40a88f9d02ae052c7f280c90506429402083ed00d60ed42358eeb1dd2003c25a847d04f60a241a883b3118a44bc205832109c213644cc89a70bc620ec1e5894912c625944b3891b145e038442a86c904aa05e40b383f9149223ea205c04108190ece141873116562c0417c845c86b7094c8998283214a00ac14383ed001e11f41ad840b00560a1c1cb826301aa49641d98b2909c2127c55b43b381aa4964015828704a60fb414190a5072e0d6c1a8846b1dd63ba425a83b286b70a0c852803b050e094c89983b50056003c7f281491f3a032c01582871fca052492c836908d625fc1cb8eeb1dd2))) (q (ReplayFast.packedGroup 6 0x4fe2414c089224a434c2c091070f1e439c40e911d0a963d042b190270e7e20a49fc90bc90530224892854b1e821cfc8698581220e1e3c873881d204e4474107856300724fec04382dd20be08d49df8c6320d6018c898856706ca4454994915a903b1da43b190bd2262021c3dec2dd277d1e3e2c091070112449488e854b1e82158c86990270f1e42a47848fa720f242f43b183fd22620d9c93e478f8112449488e854b1e821604883856321a6409c7798db5217a1da44f9891314222ba49b28797226a44ac2ce91150ec3202446291388b03409c88e854b1e820224892856300ce16048738707a5ee40222c0c089224a409c88e854b1e82083c01c90d30b0242a402e9163226a1cec91d4581841e566a2a5d11d0b0242a43839107011244943b3854b0e7e434c81387611f4e439c9b08089224a1d9c02890d30f66417c7ff8faf0afe052c88a89771fcd1d8617a87048e0f44742c090a90a96434c0449125204e1c1c16f82f5217a3ea48734707a23a160485490270112449486980510a9615b4779870721ce0f347d38d8b0ec222ec433866a8e0f01ec05f81511f42052c7f380c901821cfc022827d1ffe417c0b280691622114421d93b91416461c85e47059f4e439a2a5c05121a6022489290270a76152c2ae9107222a01ec2ce81570b5e44ac05f913105ea439c5d092be8b0344748698089224a16042a5855d220e366c88a4581a23a434c2c091071b361c122c0d0d32b4244ac3af82eb00a20aac18d8089224a160488a88050ece1ce43c78a0b142e1c1a382d0d32b421d7c1758fb30b51160604491250ece1d7c86982eb1f663e8402890270afe055c0a68e31017e3f9c85e807704fe3eb482f43e1a5e642f20fcc59f1f41073e31591608113434c0fc8751204e3bcc044858107c2073c7a0959328d90cf68319130839f02242c0902703f23f9c1f09115039e22b401c808b0ea20cf488388b3268644fc45390e7046644d4ad68ab0867b14743b5876127b2170a0e7c13b0072018417b82ed05c2439c85490bd067a0f34049890d039e4a7c82f829726861c14883876b8a923c021f0c5811fce167c4598fa121ce00fc3b58f41067a0f84176874121510f862cf8fa110561d447f7881925921df4898910707c242f23b5c5810ea20be496a86a31f7502260fc8fe70ea2409c779911d01123d04ac980510b0a0be43b59107226213dc036876d0bb2167cac281571f4242f405f803f019209fc03b905f20a6059447f45d99de6564c3a8858528d9022688e81f91fce409c04580610072083c04485d905ee0bb4873823d21520f343a091152652157c04a8291121a441c94f856b052e2f543a28b2f02b11d067f380610b3e3e848f8890d253e0a54328c59d225517667f387510bb220ac2cf857d10324b247d09131220e153483245d99fce018404591152652157c04a890f13a20a4488392c90ff220a42ec86e522710a46030809512164b349799063217a4ddc8984089a04e4474107803903f23f9c030808b0112417c0428083220e42f42a687750522194499492f88ca31d442cf857d10323e8483291308523153401c806105ee0bb49f58f0121ce42a44869115253e167c2ce82911f420c948954089a04e4474107803903f23f9c030808b037608d404482f705c2439c85e81cf266e024c7d0859f26510226045911d0ca202243bd856b18c63fbc2af91148ca33f9c030808b0efa021c7f7910720a64ca42a693c683f3409c0fc801700fa01d4040807f20be3d0488390bd0402059401c881d2152434c1768ffb22da194488e8ae50a9a281496b92ee8ca3005c176916d07863fec18d9491225616049b688ad22c22a9c89a91390c1244c43a087fd031a4e7450c893283f307e4854805d0ca244742c091610c5644d4869860905da52445538ffb115a45b48959131063644e41e187410f5e1ff43de98071435194677981f9215220dc3289106940b585c7d080651de654b404a90e7026a04f41ed9067222920de2b5937f1ff24582328c1f9215219447a08ef3229a42f4813820f007201942a6937c8ca30c7c86941f9a04e07e485e85b5a572434a26fc8a921cd07e6869831f1e8216d4883856b26fe16f42d8863d226244543b781f902923e8454c912b227e0bdc87384df140a157c584905e8b6b434c18f8f41008a09f43a88ef309ee1dd447b91150b3e15f47d085b72262288c9cf854d223a22cc873859d22561d1419282950f5e4f9c4af8a03080a20dc82f85b5156e146432886c294470834107899b964a439a47bc77521a60c7c7a081f90a92463240ed0d3063e3d0401d8751002e01f4040905f220e550c88e858127024db428d9027226a182410081651d8507e68698225224a0c7c7a081f905ee439c40e853b0a92157c883911d26fe16f49c086570c7a44c4813977920bd2076112912521a60c7c7a081f905ee439c19e803b00ca0264486890b253e451c89a881d204e452c2b58756903b089489290d303f20bdc873831f1e8200ec032833d0132244494a890d253e0f34148829706361c143a2923d22560d3c4108f268eaf1f9c88344dfa1a60c7c7a0803b00ca0cf404c890b259a48bc779863d25de441c2de85bb22621dbc81992a320bd0cf6109820d223a4e0481341f9a1a60894892831f1e8200ec03284df0eae15ac2c09107223a550c82f881d204e) (q (ReplayFast.packedGroup 6 0x42a485e8089229644d40e78f410a9e00ec883914707d2257c82f922f1085073e85e803903f218b48b090a921a6016ca1e912b011208b40df905f108625b494f8295039e3e840a880c2837f016c28d872102d601dc0df8032839f00e40fc822d0c5a458485490d300b650f48958089229644d414a81cf1f4202f42cf839c83f30224217878d0072452c45d41cf85d605448548fa10082451a044c03921ce02248548045808a055617490d28113439c0448155217a0b7486941bf80b64c9493b4155a1ce05540448039229644d439d8ef11dea1da486982f51e8200ec03281bf223a461c15c8a0b1412284494f922f1226265414b82b701320f2c1e984bd0616082450641bf8112434c17a8f4100ca1da40aa803900b63bcc117862d287a44ac0fc81bf0b3e05bc0b58fa10de6417c14a9525220e10ac4af4155811200e477990d305ea3d042b1854f0ac244748839115045e18b40df816f0de502260aa90bd01123d0401c805b0662073c316851b11620f1a0e7c03900b644740e7905f24de523c8b9808308361c6c9c6851b0db6189c762433183fe566c22893b9220d05560448f41007600e48a591350e7601940aa81ff045e44742b1934f230d055686980891e82019401d8039229644d439d878d02aa44742b191870572282c1fe88b5253e13943b9829682ab05540448f410072016c779862d0a361c6c198854f220e194c29c43318072016c316943d225602247a080650ed23bcc63181f9037e167c0b78fa10de60a54883895f085605ac82f41f99e8201943b4803b0072452c89a873b222a0894402932922b105560448f410072016c0118155220e0204042905f039e44743168bcd037e06c41f1911526525dfc61a41cf8ac6082463141bf80b618b45e681b107c6167c12f4155804601943b4803b0072452c89a873b0a9e318c0df911502aa3f9c03e905f041210ac88e895f230a2f320aad0d302aa2ffc09b81f882ab04d40aa91d71f420c9432841bf8ed200ec47f408984fa00e402d82e31ffe4f3c11590bd20be017c03a807b01863f9c88390d309ee3eec0a891151f42151c4bb80c90082318c4e081bf26f501163af8fc080730114883833d0662417c03881cf0072439c8698089224a409c2a5913522de4dbc7a090bd00a251ecad1913102ae27f488a454b867a0114883803921ce152c0449125204e4d5c3158f4122c2153c804955d21510cf602291070072439c2a58089224a409c29d85831e82019c38343318662073e2a58089224a1cfc39d90a9039e44d2198c045220e00e4873854b01124494813833d21524afc4b38913066244d49ab8f410a9e4022198c03921ce02248929027067a42a495f929f1416011488383310a96434c8b78ae91e82151c028903907b7055c88a433d808a441c01c90e70a96434c0449125204e45bc7a082eb28150116198803921ce152c8698089224a409c7798569008a42a46da9161217a18ac31091350e764dbc82f97d70f024f6c36191310dea3f9c2d6806b222a0adc4018a12808b152c2b483310072439c8698089224a409c022873f257e4a7c505833d1e8201449ab91350f220f6c82f936f040642f4957878905be603a1edd0392fae055c3c09115100644c219ec3310072439c0449125067a42f43c78f08867b152c2b48ef3066f5a0c8aa9398866300e4873854b21a6022489290271de61d9c3b48763220e42f489885691b6a45949cc947b06ce42a482f863d1e8249f495f8063040205941fe95768073434c0449125007209b63b3881d220d00e62a590d3011244948138ef304da42f416e85811e820f6c01c90a900ba1d7c19b8db505a23ecc155910700fe020c7d083310a9e3f9c82f922b026e080419e458180a2160c118903a87b7152c1ed88ab22690f6e869826d217a0b742a58089224a409ca5f895f126e16043f38f4100a20f6a3f3c53b05ba153c88393fb27724e649cd905e8b03409ca5f929f14160224613912484db409c13f826d215220a44338f4100ca160402b8fa1101e44d4a5f895f12ce244c7879169222a3f9c3f38b38901f22ac2a5458184fe09b48548089224a20a44338f4100ca409c022854b1de23bd44998fa10b0244d43ad862b0a3615a42bd9107222a45043b5880f1e1d16060329027297e257c4b389131e1e44542c08756926709fc13690a90112449441488671e821cfc8138933226a28c4a5f49338112449481380450a961d6c315851b0b3e15a488a910711ff08943b58fe690cf409c022854b21a601442c1935705ea5054118940b01822c2c58891351fce417c02f8fa1297e03248bf482984da42a42a590d3011244943c78f4100a20bd41ed478f81124494032854f0ac2441c88a85818b3a44ac2c0832503f116060449125204e0114158899512be48bc15b85af0b621bd2136c54b21a602248928ef300ba0ba4136853b22c218841ed8f410a9e1584883915722290f6e29d823101823eec1cec07b222a151c883426da1a601743af82e905563bcc15683db292244ac7d98fa122c644d42a58089224a409c1368f410b064dd41188fbb073a47a488a426d8e76019401f87950572282450883fd245e244c15b8099012e45a41a781ff040204d47f3905f04da5c4a2a5d0d3011244948138ef3223a152c7a085630b02441c3c790e7103a20a4854805d22c636d489a90bd0e76) (ReplayFast.packedGroup 6 0x1cfc01c8225029642f4525947b20be2f1c8984089808a00047a080410afe44542c1911d0a76002c883876700721ecc4bb905f1fce292c0a590d2808b004485480011e8201042bf91150016441c0228a09259a25dc7f38225217a0b7c8694045802242a439f80410a76002c9919106802301040008f410072004489a863114c60fbc8b8921d017206ca008c0410a76002c883876700023d042c1911d0022417c3d989c71422281a008c75f00023d04020853b0016441c3b3803900b63bcc0b58077043e4a9c0638011217a0b6405d82ab055a0fac09a8f4b07ba124420f8e652c0e3f9c1a793a8802300047a08041007205ac10f8011226a1cec03b853b001625ac88340118c6225a2005c0011e823bccac9856d00824492000cef30002449402290a90112417c0059107010a20da005c0390002449402290a905e2439c779805b0112417c1ae90bd00ca09fc0b59381223a084c14181791de23bd427b854d02aa3f9c03e93c900223e840638037001617945c49345121a242c31e863f123248bc9c183fd08060ffc0fe816904de4c748b0857d222a04f407080e3093e0c2c23d4155808a42a400091251de600e402d808920be0d7485e8775270244742a68a4122621ddc86982ed2c2e3fbc7d09115006e1daa044c039000244949c0911d008a42a417890e70426022c0dd823b0112441c33490532a8a42f416d8c66811300e400091252702011485482f1011606ec11d911d21ce084c3a8805b1de615ac41b95312296146c01190bd226a18244c983c3263e48740d74045807200048929381223a1d4402d8ef3008a441c2b5851b0c4e055482f820927b602220aac77b1ff25e7a044cfe7007602243a09114811300e402d8001224a01148839531217a434c032856b229644d401d9381223a157c83880992262243440d929f2592451c17b90e6808b00e40009125270244742a680670a3a00ec022905f20a608247bb4045811242f401c8001224a4e0488e854d0076022c047808321ce084c0229135229615f42da8fe726520a448694089807200048929381223a153401d875100b63bccaa1877520be022488a859f0afa16747d0851b22564c743a28295064a54944af93e723ae07fc91783fd026a04dc8cf8fe7069e09bcb894089807600e4000912527024474aa1877520be1dac7f3807d11ed01163a4803b2a5e0f3c8bd4001800242f40449107008214ec04580390a22011488a81552152073c0fc807f0106439c7f3932920be25dc96b955082ab000485e8089220e1d9c01d876b1fce01fc0e74045808214ec01c857b0b3e167488e8fa122560114854952503fe09d2022c59f008215ec288850f000242f4045803900b6073c0fc8023010608ec90b81b08003010429d80390ed20004022890d12164a7c966850f02aa15ec2b3859f0b3a44748838fa122561ecc14a905f13d642a20aac0410a22000401c822f02aa42a2117d115008a242c9179457069e244c508890d253e00043b480410a76022c01d899523a60894869831b0ff220244029139225613942d181590751011603280410a76022c01c8045215200ec5af809903fe08bc2bd911d04eb082482f816b00b6143c2cf921724ed08be88a8225265101160008045007105560aa8fc080031da4020853b0072439c78490d321520a0c13a822f1f420ce453191350e762ba4abd8a0920be4b349e4859f0a76022c99492f30002441c1098569223909d63b480410a7600e44858913245e28444218ae920be44d40b58a63243a3c42117c03700ca14ec787952d045d02260438088845f44542bd911c839f073c86941f985ae3f020e7c089220e1d9c14280410a7600e477981f922621e0c1b393bf0f7a0b5487390a9039e00ec88e857b222a1dac7f3822f026a04f47d093c904ea0b4c986422f8076546a0fcc089220e1d9c04580410a761e3401c805b1de607e488e8597039e439c16e82d12152167c7d0822f20be08243d992d7176108be142803900b605aca47841b05960d3c8a891c31fcd07e603380410af644544fe91410e722cca0e7c0390426566c854875f05aa3ecc53e8fa1225600dc7894089850a010429d80391de615a42b3911d222a022489887631006434c6da90a90076474c508891323da3f9c1b2906b05ba439c10991c70016417c0dfd3c91f41022604490e70f7a434a044c0410ace44542b4911d050a14ec01c8ef30426434c6da8367215249f439f803b07fa4abc89a808922562014a9287971f42282c508929f12260a5c8e383c320be05ac8bb40898eb641cc2dc92c0808300e402d914b226a1cec04480411e8206fc854803b228e4a7c50581cf287a44ac7539131045e1e5c991880503f108be2a7856103f32c8488341cf837e42a40448039229644d40208f410076451c94f8a0b12ca28bc1e786090c5a1c3c2b1911c837f00e48a58089085e1e348b0862d117501060df803900b601e402090a90ebe458416c82ad034a0302020c1cf223a06fc0448039229644d477981f900824a7c5058a071322441a020c039229644d48a38041045d07e601c81bf00b650f489581f9052a08be7d0974121a507e601c805b287a44ac0df929f14163a9c898947b21a5073e0df8039177e434a0dfc039229644d4044873b217a07e431691612152073cabd8f0920be3d0410f81be839f00e40fc862d22c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae47f38061012624344889271253e4a6406390e717a642a4aaf853b0b0e15c488e91070c1e605c831905f2d5a44c204ac0871fd5018e03190d280e31aa411e40638016409c00090f700723d0488a855500e2018c8738be5215201b402392b92c2e3f9c7d0806101920254486927112321424070870d0a0d01c62da932880c700e47a0808f20be018c00090f70aaa01b40059027008e02544869271037a0222036c0391e82002c813820d0402439c047905e8073000487b800b204e011c3be8ef31ffa01e44dd90a92a3e0d3c01c8fa10b6a3f9c064806d222a04e4869947b226201c407183252256551c29d8579104e441a038c74b123a246c50e89b7190e2484895853b2a8d01b62c5874d22560c94869858b000243dc7dd8fc708a21d3c8739135079a184c14940678c263b0a01cc00121ee3bcc7fe90a90e9601e4a8f877d137613241fe800b204e012c022803925720dcc1b7814706f63bfca4a80bb220e14ec2c681d5223a417c0388066808b162c0a940399fce012c03c877d1376002c88a80450072441c9728579018211449db4039a0be01a400090f71de63ff4854874b0efa26ec1fe80790016409c28e853d00ce44742c68ad300720302033d0531cdd00e67798ffd2152002c813823700722c5a022c04b000243dc7798ffd21521df44dd80790016409c04790e72616441c29e8067044e0112033c04b000243dc060858d008b3fdc88e4039800243dc29e8ff4802351ec898400b8efa0a140008ef3001618f401c80111e82292403c89bb009a4b9488e951f0992414c0b5821f14964cec20e8033127648a418a86bd0922034c12c8639287649da008c039222a000487b8ef3011600f42aa801120be018c02290a905e23aa48b890e700fe44d410393290e8e30dc04a40458022417c01c911500ce01148734067800243dc3a58555007a30dc8e34011807244543be82851de605ac04780832c7a439c754834f215200448839343223a084c03385b51fcd019e00090f70aaa00f4030813b27d202647d0890b00a6247c9e6803280233bcc0418ea92152023c873877d2c7a05ac00090f7007244542aa803d01160a1428e806727d22bd47d08fe72652014c00880970b22243411189be8073002c00090f700da3d0401e80390a76161c2b8911d220e414c033808f0106439c109809912164b3486992b926ee3f9c9cb9130807301b47a0800b0c7a1df400090f72732441c2a18039223a229c89a815520be0574854815faabe434a0aec00121ee00f4595815d238d05563be8039223a229c89a806d1e82000487b800b0c7a4e6488385430e9a3bcc0478083115a439c75490a9079e56b46c5403980da3d0400090f7001618f49cc91070a861df43a6912b050a3bcc829808f010658f48738ea90072084c8548fe72a4a06fa036c00b0c7a29242c592e5223a0274829400b801601b40aa8f410b160b8a0aac00121ee023c82f80c713724a6445988a9223a44d42ac82090c1a1a12063c00121ee22cc454911d270a44d2036c00121ee002c17890a90092023c82f806d1e822924171911d0a7615e488380710a42270493892d3011322a489a406d80160bc48549115008b000487b85550092023c82f88af116644e4454911d0dca44d4104941a8023445409d8103000243dc2aa808b0111002e3be800121ee439c0058f41002216d47f38045222a4ca42aa806d01132ffc0af83932a8e0d9c6d7912b0ffe44c2036c00121ee1554030803d20d658f4883905f040e4f1a022c5b51fce00440058f4121ce1df401c906b2c7a0b34883905f040e000487b85431b56110463140398efa1d3489590e7000243dc7798039220e021cb419399277216bc75484c9226242a40228559223a4d0c32a88a70c9e188c816847f09160ef489a925f079e3e841a58b9a808b434c3a6912b000243dc41587ad1b5e1d3c3fe913522724a6c456911c80731df400090f7007a150c86983671056557c89887ad21524e5c3a789c10cb644d2008c00b21ce3bcc29d8011220e15d42b88087223a3aa485485b5000243dc94d91351e82084c88a9329229e244494c88a122721b94343401180163d04033853b000243dc779803900fe0dcc754913121521db400885248073002c29d803900163d04033853b21ce000487b8587223a14844e089c924e224549c2952f226a45c485440399e82019c00090f7007a4ca49e1809680170a1403c804d2a3e0d3c005809d02d6292c29d8579006604d408c9107018e3f9c036938f0a41002e03c951f0efa26ec2648ef31ffa42a482f902d084e002c29d8579220e01c400090f70a42004658689c08017013414280790efa26ec1de80330916547c2648ef31492447400090f7292a0304005910725ca37ec7b094408017147429f86691b550006779803900b600047a0800b220e004489287512702161488e914b226a011485e877d1ffa5614171807905ce0b3c4dd90a9222a439c060809d0536412c1e7854520a638fa022c039002244949c0911d00023d042c2800b220e0ac40398775008a027482f905321a60c7c8a485d90dea3eec115852721ce27242028f8a808b0044892800100833d0417c90d2802300047a080410afe002c02290d300223ed485e4011808202244e38a11002242a439f853b230d011600890a90016441c0008f41008215fc88a90d3008a) (ReplayFast.packedGroup 6 0x44740338579220e28e458a905e80cf002c85e90e70072409c0318041001e3d0404e806680db002c85e90e7001e3d0401c9027009a018c020858d2696019e6ca905e8073002c85e80452152018c020800f1e82000487b806721ce2f4c7fb895f223a4b342c680390175019e03180452152000487b88b3223a42444dc8a2f0c1e22a489a83d50e110116022911d1166003c7a08045223a40d482f8067204e059400090f7008e018c8738203235e2c5a033c00f1e82011488e903520be16340318041001642f41788d9521cd01160078f410082019c88393110506018c00590bd000243dc3368045204e0bc48b8808f226a18f433487470c1a4bbc03b816b14962704073927101c5011600090f70c1e01b43bb9131001642f40078f410082019c8838775009e018c7d8905f00ee022405380a50b16053402280bf1fce1bd47d08135104d029e03687772262003c7a0804100ce441c031800121ee183c00590bd0eea3ec482f808921ce01dc0bc931105e612a4027913507ea1d1c0de83b9076e4af493389b30c7a4b3406081fd272e02fc08b8fe68113003c7a0804100ce441c031800b217a000487b82ef014d01b60078f410082019c8838063001642f400090f700da0bc417780a7204d01b603680890cda003c7a0804100ce441c988828300c6002c85e800121ee439c060863d0cd24bbc4e089c524e24a64070902722e205ac525913501ce1d1c30680e38a163e82070c60f1d8103060078f410b16002c85e804100ce441c031800121ee023c81380a5014f401c89a40a5a1ce084488a800121ee183c0238063014e1b944509138811f439c00590bd001e3d040208067220e1dd498882f30952018c00090f722e244d430689e920be562499d942b2bd902260078f410cda0104033910705e60f0c031800b217a000487b8077014a417c829866925e6270449893cb204e0bc464790e680db01043a987ad001e3d0417996892621019e17993110ea60a0c972877b0af21eb4423831280c701040078f41000243dc29d8063223a154429f9115220e1dec03390a90ea6562cbc440678082003c7a0800121ee018c88e853f220e154488a95951f4214ec3bd874d22560c9486981571f8e3bfc3a7804d226a462c81383d505250106007804080c714ec0078f4100c642a40278067220e01ec3bd97c90181019e4598063215214ec00090f70a7a4454005800f1e82013c0a6875310321bd485e90e7206a417c202842905e635fc1bc95a12fd1018e45990e70a76003c7a0800121ee0a2c8698039220e14f488a88a71f763efc89a83f70d46409c1e793c08073000487b8049001e3d0403d934327a2229c82f9027226a080c0b28066801f000487b803921ce2ca401c90e7000243dc00590bd00c6003c813820f00ca2acc044400f80da1ddc031803921ce002c85e800121ee0bc485490d305ee206c4549135011e4e1489589bd115e24545af800f026a0cfc3cc408fa1a6000487b874b0cda019401e8ef3226a18349c28ab3048a26cc4de81ff04120c6c192922f122a240482f8fa116be0a5c0b58053026a0f0c0d781b5074e09641a7836b06c218cc15984910bfe0ff48ce406da26201b489587af000243dc3a1800b217a1dbc031803921ce019401e827f09ea3bc477a808f05e242a407091350c1a4e145598245136626f4104922f1406240415b93f310760a5c1a99489131a0a3a070c03909bd023e00590bd00c6000487b806d22561d0c81380651aed01b6031803921ce002c85e8065000243dc03690a905e2409c6bb8747226a0f9c19d90d280db002c85e91310ede018c01c90e700ca000487b803d1de61d2c8698d7705ee2084813806d222a16847d0906f1fce16c4199814f220e550c82f8221011e0c6c7f892ca811f01f41d383ad069e0da427182b7092225cc0b889c7302901b600590bd00ca000487b90d3104200e487382f70ede00f45ba90711f423f9c1a08149011e558c1d34063933600e600590bd00ca000487b803d00c600e44b98913138e54b404c911d040e417c9a180ba80c7018c854800121ee14ec2a18555220e44543bd815e8073002c85e8065000243dc01e8039136626f448a952d01324474103905f26861d5a01cc00b217a000487b803d0072417c4ff85088073000487b8039220e018c8549343223a4e1489a806d13ce409a036d17105da434a01cc06321520a0c00590bd00ca000487b803d13de467c9c1905f069e0ff403689c9122a54b401c8099012e447481381ff026a01640b580e1025a5c4a070c0632152002c85e806501164ca40498587154e434a036c00b07c1018e031806d121a031e938808e81774bcc8834093a17a44c437a9074811f0004aec90f680db002c85e800121ee018c01e952d238e447482f9343220e002c85e8ff11631018e00590bd00ca000487b803d0a8615642aa9107223a44549a185b120be229c2029135228e257c91782b30b5e1bd2005c00b05c2434a01cc5432011002e3be800121ee002c81380391e82018c04990a921a64ae44158fe700c201b487390370a76150c2ac87ad220e44743a79737010e44d4be48ab080db024c854806d00723d040059027011e031c45988a920be26e488e913502ca24d4ac64093a1a6024c01c8f412572585c7f381371f41024e031806d00723d0400090f70016409c023877d21a6)) (q (ReplayFast.packedGroup 6 0xacbb388c5118e17842d3808900ce0094144810302424964207834509b226944d3922112920e640bc9581012644047fc85390b7e1af4036863681271c8400e802f0e66146cb6086070d861b2c135809b15dd018e015808f07165d9c46288c70bc2169c04480672a56494c1a282491d4a018c0128eb1047e00ac09a8721050a007414184d91d5e3bb47648ec71d4626943a480cb13320f2c41d829712ca259c517891310aa2d7c304853b0a35023e01580890bc2019c0249572811303dc4be40798bc203d42d4406d915a22c4bc94067805605440a58157009204d43978729050a019c35f85a70b8a3b2475c8eaf229201ac0648ee50ed21fdc1a7940480cf019c01581510296055c039806d0b4d01ce39787290b8627b4463925280db1ca4390866a80cf00ac0a881570b51018e25c84bb15b5012601583a11635011e35297ee808b17f434786d90a663b12021c8df094e1e62020c8330f6220d201ec12b024a00cc94b971880731e9c1c68305009e0bfa01ac41f083a1242008c8c110f9003e0b2806911d9002e03480c911e900060059125000243dc007855b1e82154c88a8541220e00448548d9b21a5004600890e7001e14ec00090f7001644942a991150a82441c0318557223a156c7a08ef3006a089c116905f204e4afc4af922f20660cdc85e40358022439c007853b000243dc00591250aa644542a0910700c6156c7a0807b0aae4474869804302ae42f49de80bd204e006c95f895f245e40cc82f86570b624d42008c00b224a000487b800f0ab63d042a991150aae447429d82311582434a007c00121ee002c892800f1e8200d488a8011121a49c47bd40118082439c0058001001e00e401a8593222a434c87b8f41007a44948f68f7d1fce417c0228065217a1e241b2963d00222c148984045801600e4000800f006a164c2cc8f410082439c87b91251efa417c32b803d222a47b47f380991e1e07fc1068fa1166a2baa020c00b0002003c87b8f41007a4494020800b0002434c02290f7149a449201ac00f1e82000487b800b224a1cf401a890b12264b34508852300cd00d60078f410072002c892800121ee00d42b785b10a5214b488e8fe700c2463c782902703fe08248c8905e806b000487b800f1e82002c03c91248023018459b400fa1a6000487b800b224a1cf4007912b00da445440280110f26182c4918a0b141200d402380491f4249c491790272152054419c850514c60bac7d5913514960f94306905f21ce4474421822d1f1242f2008c00b224a1da43b18011217901b601c800b224a000403990f6801f00e40059125000243dc0449131001e44542c481570b5e01b2007d5a121520224898947b217a003c00591250ed2000487b80490072023c89a908b223a15dc05d408f800243dc024800b224a1d8400090f70016449439e8d2e8113000487b95a12152012400591250e7a1d8c697800b224a000487b803910064454039c58902ae15cc036d11d15ee441a01cc00121ee002c892873d00da01cc88380390f2a20748694039800243dc01c8f41007a002c89280418082282a039c00121ee00e47a0800b1f4a4492036c0391e82002c892800121ee01b403980799f4a441a036c06d222a000487b80391e8200f40059125121a49c4963407380da4454873800121ee00e47a0803d0016449439e91ed1efa3f9c82f85bd22621d8c401879505f6282c7d0927100e644747f9952d204e42f414293c880e700e47a0800b224a000487b86572fae4e6439490bd27924624106902680db439c00090f700723d04005912500da28245089043245e441c4898f7d20be16bc2d88fe700c23c14049821316124e62036c00121ee002c892873d2646019e3ca910700c7002c8928763163d0116005826d224900e68698045220e00e485e82df2e823e84031911d0016449400090f715f627641ed40638016449401c90bd008a441c03190a905be1d9c03c93d1204e1c1401c90bd28f60b7c0228231282a3eec2e140639c62013c0059125000243dca3d9741146e055c8988fa11fce445440185d4808b434c01c90bd273218f43c4968300f20a1400090f70016449439e82df2e820d349dc906b1fce0ff4b8f8043223a011481389b1137a2404031804f21524afc873941f20be01a4737406380f20a145b4803303c60ef4a564045809a0274019816f0ccd010eba082df20d65c7c1b1834f27720ff43c4834d1fce4e6431e8079050a002c8928bbf0cae409c82f816500d2010c873865504060ef40e880331272013c94f92bf2151010eba08fa10192000487b804309ea3bcc5809375215204d413e88f4807300e48548045225656848694045807242a400591250ed2000487b873d008a1e4c505927114423e84031910716065e240a890d280c7000487b800b224a1da439e88ef008b00e4854804f0016449400090f7100a434c88a82eb1b36055c7dd9107017e01149388a211f420ce4010923f054d011603989c127dd00e60059125018e282c01c4041a4e255d201cc001145243da007c00121ee002c52791248017000487b800b217a003c7a0804100c6011485490d30072409c033822b00da4f3c061807b02a2441c7d092f326d22482036c00b217a0114854800f1e82018c00090f70af226d488340678072409c02290a900c6003c7a0800b217a000487b90e700da) (q (ReplayFast.packedGroup 6 0x192c4f2895d175e0f7c15542df915622c44674283888a0a0a14dc29b15a213d427d84b305ee1b343628afd05be276c4fb86eb11aa47945e588d704562e1a17bc04717890a6e02384fb09f2090c36881c505362794481895d04d211dc4e786c517890bc61328a64808f52844758047170d0bbe0c282f685d33fe42fe824d04960ba40f0853528410ba6035801d0a3218d216dc51900390896437924e808f011c1fd8047154617aca5a86fd05d2501c11282ef0c120b6a177c2e90bd61bf4a5a82ef044b06e411242ef83722bc2174c8dd27c508961748b9f05a60bea0dcc69d286d050e0e68b6d0372192a03dc83110b20222023c5e9286e5124551866d060a011c03d8aed05d21a545c8407b94da19b417886d52892011c2e7809105f20bbc4e680d51256050c08185dd251a089403d8f38860b0bc45369449286e011c18982490daa0c7c36181690cda011c34e83050b9e0cc45398a81152212e43649219004e29fa182c30517190cc633685dd01220bbc06a928d28f24b8479c431f8bba2354167431384921b54acf81312b9a08943fa92a32f3d0bc6a248047172a2a741898af9286e1a740b482f0862750dc336869505d22eda178cba705e219fc54e430595760b4c54642fb958a0ba453942db95520b6c53c42f989ea13dc048856485e30bc456642f78122250a179d0310c2d0bc654e82d3174d0bbe04884f509ee05142b289cb124d01ee028807b01790ba6368829b03725eca173c18f02550b8e24c843727ee4512170c43513ad0b7ea2c84da85b70b4c57842d7838e18ea169c4f509f61b240c192072dcd0b461db96a2859f1b5c38042cd91ba1c0215cc8e317950ace2879507005e1f64afe81b083572e9c0d58b58855b2d747858b72855709a425d8b868273090c27d84f90d7625744a8826b0272095a153c0b502b10a8605a8238853713ec27b81c50c950a4e30d86af0c3d0a463be802a851f0a3c8f7854323f90a3e2ad854f23c50a2646b92ea850f12cc43581a9048e1b0c56580e1062e1804015809d2e76171c29b801c850b218c1d98ac285070edc7b24107861e0e1c044882f020d09d627c84fb133d09be43186330b4a17fc3e4802a84db1e942f8859884c7268c3304259a1ae437c2a090d884a71b5c122c12d11e508fe3678d6a84631b7404d822f848e2a94361422b894a50a2112c5dd0b81088e2429256843f1e7c3ce8db084271a9c8d6420dad4e2b0a103d015028f051c1038c4d0316327a103c181030a344a0a3ccf31902060c71e4043828e5b12001c003008500f6001803c83f3000c56a41e780062a120efc00308f1073e00193c88397000c31241bf8006426a0dec00303bd06c6001933e835f000ca344171800650220b4c0031525059e00187d082bf000c8d4415d80064b9a0aac0030dc5054e0018312829b000c42f413f80064ab209bc003254104b600192968257000c945412580064a2208bc00324d5039e001879881c7000c92440e18006491a065c0030fd1031e00192428183000c90040bf800647fa05dc00323e9029e00191de814b000c405409d8006460204dc003025902660019150812f000c87640938006423a047c0031f85022600187ea80e7000c7c0406d8006079a035c0031ed901960018f628067000c436402f80062172015c0030e6900760018032800b1e9428d4003963600140328003005e2b241ba84631ef100165678b1b0006001401588d5003a00bc144828300d612b494281b12ad101ae00e802f035e01ac5ad8181154101ae001901280cf12b4b33406580060a1a015cb1b0006297c015406389565dfa024d04d2446484201bc8632cdd009624a81ca800701241298b1b0006012401585e10e5e1ca41428283071642fc8559117006e3fa40128065225a018c3fb9132804b00dc0158049071617843978729004a02dc3fb977480cb445c09a81591e86168c15090f8806f000c01585e10092445c77b8efb050642ac14290bf294204d4081814b02923d0cbb38fa30b4e019401b90e905ee449c2b0836c806f0a1485f8f4300ca00dc14190ab085e0c0c03388cf226e12b48a383cf12ce2d545ab89130b96025a033cef90e420074464925302ce450488485bb0ad64aec28d40638ffe0d545a0406181ea1b7409093b280070124131802b0bc2019c02481350e5e1ca414280250506018c0a4806d13da170cbba853b02ce01cc0018f2d1e5e3c5c3b7806b06aa0adc4b6896f24e22744aec85d701123cd2001c53b050a0a0c00190931fa600ec0308097121a243c93889d12bb2175c85880898ffe200c2d1856b2241000e29d80891fa241c4001954e811314ec01d8b5f054241c44878fd913a2168c2b585d71fc620147f04073850a0a0c84e8f391fba42d45af806b0ede0d54836406d8056018c07a81490bc2019c02481350e5e1ca401295b500da494c24984ad118e01ccbba87f707162c6a039c0d5005e1ccc51395070c0e1b0c36a813f16ee2afc40a84d9134e2e8c36397ce80db1c84142801d0506120c0568ec91d8e3b84752806d05423b642d184f10a3501b629d828505063b247638ee11d4a2d7c486890f24e22744aec85d71db23b9c2b588051dc9018e5c2802b0bc2169cbb380670e5e1ca4012808f0716018c24489ed00da171403997750dba15ac267844f2f2501b6394872f00c627b425a8489011e) (ReplayFast.packedGroup 6 0x2a8c217817917320a845364143800e07e401882f70d8e11dc5de8675028652ec551414388de11dc1ef82f70d9e07e401886c7170e2e640a188db1796214453680b50be655b458e43cb896213c20a1c86307c1001e5de80070c1200c417b86c703f2052436786eb13ea278438b84fb0e221c2c27b81432ee621e451a8a2d109a45aa003c03105ee1b1c0fc814908de1b3c37589f71292095423b89db13ea278438b84fb0e2213dc5de94bb02865dcc43c8a35126228b40038df3175d001e01882f70d8e1c5c27a8013000e13ec385818d109e1852150c6a105410efe434966e86cb0bdc3668bbc83f307e446a803105ee1b1c25383df077e252c4ee8baf289a233c5ae884906c90efe0fc83df175e23540188df3289a2d720fcc1f9170d0ece1df950483f30bdc46b803111aa1b1c1d983cb03f22f2c55183dd16ba0f6c6f9867b12962e644ee836510920f86b428b1c87bb1a6c42395ad10ca116c019888311710f2e17b88d717960f2c46a83d287b70bdc0188df30316252c4ee833887a70bdc01884fb175e2ef433787d3289a232c424917916b90f2e17b88d707950ece1d983cbafc62f2a1d9c2d3175d07e65d78bcb11861a3c0fc87cf0f8a0e76441887f00550b4e17b80310cfa0b4a1ccc0d50f725d9a1bdc31502590de636e81210bc217121bac17926bd030612483c70bbe33443e986c30b4a180c3028057017e03021b9c0d519a10dbe46f975686db00cc418436b8fb6234a1b4c7cb091d0d9e34882e886cb00c427a84fb031618721b1c5290bb65afa1b0c5f3048e1b6451392fb0d86046c08e86050039074649e81d086a71b6c12385db144e1b0c97d86050135057626386db02ba1bda023c5f3220100c6023803117890cde2ed9506806300c456842fb8a6a0d52018c35300622ebc33d866f17322ef429482fb24b213d427b833721f6167c87543378ba247cc5e541cf89660cdca7381cf04b50d760f0925906ab03b407d801c86a700c4a318aa30cee102c5de434d8a1e21ac2ed826f0a565f7a1a2caa30cfa2eba19fcbbd0cde2eba19ed6f70b1e144405f433b93460ab219cc4f509f61b1430b433780b6452ca1e8ac286670f3486e4331a9fe52cca85818f01350c7e46d80650d36220cb6a43139092483a0e7c5a3158505760e788f2812f026c513403195a2025c018414989f613e412186cf0d0500c6123815d11aa236c1788bbd1796052457e86db2b222ebc0238bc50d8a13d427d803106250526259824702923fe45d74149808e2f1425d86cf09ea13ec3629305029227dc23789db10a2185c53682f382f209820aec4b3008e13d427d946b29a251d44248bc5177a2ebc36287d30c2a2f2c4ed89f706262e1ca3e8a6d0ba205741798afc82bb574c992950b02b90c4e0238bc5055a0beea5a8a6c85e71b3c37442f191be2e1a16dcff903be09341258ed9023a0b6a160c12303bd025e04b8ad0855b235c5a3425da9664964072950b05cd025ea5a80968357067c12e967703550a6e26380a6828713ec27b8142835752f423f80ed2632049400e847d0d46599413840e3899a02641384097812e011c07188d523ca0bc446a94d11092479427a84fb0d9a06aca31829b0d8a18544ed89f7055a29645c185d10dd10ab646a91e511ae2f2a14dc2c116f106ae46a946b09ea5714a59925902f2168c76b8edb05362eba071c0970356038a14dc4f509f613e436282f28357238cae294b302f206ac36684f509f62ebc362861713b627dc37541ab808e3d4453240e3808e038c5e24163a9664964a85816281c72e1c07181ab0d9a13d427d91f3174e1b1401886ea8357518c04b40e3812e518c36681ab09f613e423a8477096e12ec25c86830d8a2d9c57880e3167506ae53686cd09f613e42e886ef13ea28044d784d908de11b44d086c5175d058e07682e6812f025c551414989f613e41218682812f06ac0e280971552071c55a84cb2c9d025e17b81ab053607140e3814905f606ec04b8af102c62d9a04bc09711aa535204bc1c5038e025c21b82ad159252d457c8bb914a10ab6a5a82ac812f4e840dd8adf1696025ca4d42fb83762b9c5b1816389963bf204bc4b32966025c0408162855b091c0e381bb15920ab452b84cb03520bea156c247037606a41568bb91cda132c17dc6dd060a09c2156c43705f617443778a01135e0ab2182c3130d850b0646a88d723ca2e9a0afc849249d052625284db02921294029825e829306ec0e28149094a13440e3815f1d122bc4571819724da03b400e82c1063e1bba160c4fb09ee27d44f0977310e22b5c22382c082bf06ec182815f28ee2bc2182c1bb0046020403f8163036a3b745b3416389ea13dc182414991aa0cc4263816304e251fc936805302920be2182d0eb0c5a43f217cc163098e1294123946b072a522c4718333074e12440b6809883570bdc366829b09f613dc32589e5128a0be4568830511aa06ac198972d085e5c6a198c3df15e106ae182829b05ee2b4446a84f5296606aca688b790c5e18c487741ab89ee13ec366864b13ca2514a5981790432235446b843723ca06aa18fcae728fa238c52885d115f10c4e300809a860b0a6c5d782f70d9a13dc27d864b120627e4377829b15a20be41828ac917950c1625985c90ba22bf4536812103950bee9d08b58855b119c908843705590be627b84fb0d9a)))) (q (q (ReplayFast.packedGroup 6 0xfbe46188d907c71f2403943e1886e06043e1400f8272003a1e4c0d52cf904e646e94a0820f12c4a3a40f991b612c43ea88cd2dfe2164083400f9d3a003c07c88d52cce120c24987d311964794ad48c3f0bbe569c2d280d50042015c98d80cb0dba0f243f885c3027220b21e4c3e11a4e35c471386c707925e821f0cd0d1ab6384c363825707934e2c44e40cba582032a07cc00f1d020f841e487d301f2569a1e4c3e107923a040078c3f2cba389c6938a971bf10f868f9800e87935f740074345892e443a07cc0d51a4e29d46b8409992f2125425c830b07925222007c00f1d3900a607c801c801f3a7c1c3800f005230fc74080991bf2174469386c703f2291490c8d71020654041a24099870e12c404c87dd249e13c4bf488491a4e3a5c72781f92a2235c4b1b8e68813312c41c380990fba493c27888651c9e125426c89a71292349c6f98e96870f0f8c740400f9d3e30fc01483e11d02174400794631bf23a5c24b8386801f003c93f8d7087c3025c00743438f1a228410641d1833a219422d97e90686096a007c029187e487474f8e8102c65f142e881d11bf2518c3628497001e387a0e8d7c50dda27d49108d71113a389a0cdd4b30336074492c40299d3a30fc1f08e8107c600a474f85d11bf20fbcbe294f11a4d0fc6363921887df0f8c6fc927f01325cbc4d3894929ee349a014cc3f07de0f8474080291d3e32bc92c80d5067e5f1425983e3187e37e424b972f1f9626944d589ad0d8a488449489a305a60514156866d0412484c6b3834d1ac500a661f802907df174474f426384c626b2014ce9f195e30fc1f08e8107c60fbc12386dd2b3e0a1c99e8e970cfa2ee421b84351c9e00a473443ef987e37e41f183a901325cbc4d689a3055a1a049418e8c82a712cc123815287d7061410c43e982e65bca1f3c1730c0d0f8661f921d07ce0f846558e7f04ca033c7258d231ada235421b84bb07d10f861f3921d187e3a041f183e107d61b1c362950f1a350fae19f97c51f96126469343e7a4fe0f9c90e8c3f195639fc1328e25019e392c69188d5097210dc1f4c9d72a1e3a4a1f3d21d187e3a04ad487dd249e235443197e9114a3a7c0d98e4f195e10dc5dc90150cfa54e21f2c7db0f9600aa1f1c8d71d3d0f862e88d2503f235ba1eec0fd03590f6e3c3888a87a7127412b43878d8a1bea1bac8490c390d969c594f686b70c0c45083f6868b12dc734433f897635c2007d4e11acd001e003800e8017001c005402d800e00b200ac00700290cee00387188673001c21d42f781225ae2178c5a50d86140c1f842d381225c0a15cd0f90df243ba155c38706b504fe33e82ac813312e47134029834e12ac1db8445287e239c014813f01325cea150c0ff2be50a7e25c830b2bb6572a13ac4b90519094e2d9910a845310d4b0641f9882629d2066c1c3103d014e12f84db00a6132c12980cd2825074607582e6835b493c3ee86c3107e16ac2d492bb0eb64a9400d860682a70c140e5414990de12b40d6809b0395049636b84c7094e239414f82292939038ea59818f24b2542c07180ed0249050e3ea86dd0492493c66885df0b4a4b043ad92bb01fa02fc0a9851b0a564ffa09cc7a526fd025e18783f907025392018c8eb2755004e19d89ac8023180c015400780262f2c003813911b60f4a003c03100222e1c24c800703f20bdc04b8baf24fe2d1425c83753009025e0098bcb000e00c40088b87093207e417b86c705a62a8cb2d976f168a29b425c921909b22cc44d387d71292095c06a95a6802700c40088b870932001c0fc82f702722ebc1698aa30026596c0ee869b2ede2d1453684b909b260144d681790316268c5ae82ad201a116c33d8239173202bc04b401380222e1c1b28143002504e60188011170e12640fc82f70d8e04e45a284b909b260144d389ad02f225244d1825701aa4d7c1b28bbd1f960c042e49101173104e693f8006802700c424c81f905ee1b1c12084fb09f21a0c23b910e800f001c57e40118022001c9f88afc8023004400381f900620bdc57e8aa307be2ebc0c1833913b627dcad986ef14da174415c401187be0a82006c0b302b5001e0088031001a4a145ae849d000e07e417b83df26be2e1c0bc84bb30090046006800705ee1b3c0fc80310d8e00449af88db02f22f2c12a94ef05ee13d42e882db14d900460098030801b00c40a48011001a004e24c82f08023052425d82f0801b052417882f7001a484c91089a5027100360a4827505e219b400382f70d9e00c4363824109f613dc27c81bb001a0044217820b154608dc0bc8255128e26847518edf0cbe3ada008c2f70d9e07e401886c7048213ec27c84d7134a268444c8ed4801b052413a82f1000e18f417b86cf03f200c4363824109f613e4000800d09ae26944d389a11292004412a400d8e2e004c0068711041610240e88876802300040a48275000e18f40088ed5114a2ebc3088eee84eb052417b86cf04ea0bc2008c00d0e221024555893d002109d601882f70d8e07e4887414985ee07e401886c704ea3bec0a4427583f213dc88480070a5209d2150c34505ed09d617b8b990cf62eba09cc1f92f19001e003813902870cfc17b4139800e0bdc36781f900621b1c12084fb09f20f7c0a186bb04ea25744d7895113ee1bb45c38bbd0556126425d97b309ae485433a81bb0272) (q (ReplayFast.packedGroup 6 0x3e6b4480f8880700d420143b391020eca021c07500850256aaa8094820b132408245698d8a508a2b3c4bb29d9159633b97f68ab7127ca1645578d8e1ba21a2c6c50689153e25c84bb1a89152e25c8c168a8b1ee4b15454193c6198229cc6c709320c82157c435055d14de2199244802b24d400a4527892e5a72292c7b911850a768a2829c8a4712e4b9742af893231ca02cc0d514b50156157805900aa096a026c04b0099148698981b08a3f156c8c4451b8982305a066c67d0199143649f82e513b627e4a2586e8815b14a4056850c8a232fcc6f98bde8a1b14a436c94330d850b26164888908510d9e36c83668a17346433d8d208a1324b4654450784d64e2cbec4035806a56a2282d3311e323ccc1088f3a806b237c01a44fb88be5d42267c6cf12a62272241cc7b0cf631e2209d43d0b4d01f6986807d082511061ce88bc885749f445688950efa5d4c33443e591aa47221e5c6c70cf64b7a1e0c3b103025a4a1d7c5630aae3d6a1b5c6c725690d1e25d8346861b2124186436991ae310a1a5c8d52e390d1e834889c867b08d404e42e9896e355201ad67b00690aae25b828c853b3924b728c8884e717f4347951284b31b1c3628d0a81fb39f471d8df31a2103be22087a70a1900d607791c90069015e34b805681df236c01a40578bbe1b6429487a5067a0d8a01ac6d9006a0114077868f243a0ba402b40ef8d1e4d7443f83e50795015e34785fd10c6506201ad5a9006a1a6c36c829d01de14a4b7b904b00ae075c0f083c104b103be90e829d006a1a6c07786d914a603f4a5381e303c2493c424885910c2210415582590cba0da436185cb1dc619ec61d425994a61b6433182590d824a1c139924b013a133a155cbe9185a30cc60d951118490a7601a869b03ba03f2077c0350d3656a401a80ef01f908d612583ae81fb294c33484770db2294c333860307ca1b04a53853501fa10ac04e85b109064c342d440fd94a611dc36c80fd046a199c2d5860307c908d6028805b046903be01a81dd03c2075c0f186d901de5bdc1e082592d5609cc04e80eb049a133c925427381fa0a7212cc6d904b20d1a077d21d006a07840eb865d01de09cc075842b049a4f6a139c0fd00a249ea077c1dd03c2075c0f1827301d610ac0db80ef0b62027411e961308c60eaa139c53301fa09cc187829d89621f74769427381fa4a4c00c8fd50756118c14e830304b3228492741f1896221841b541e990c200aa099ce431a32062c7434035806a1a5c01a85290db25bdc1b18a270bb656a43ee924f0b4a16a402b88610a2603bc03e80e100da04ca02bc4b10a521b64b7b8669111a220c1f288d2806b48741398027243a096492787dd0db2221c4308859006a199c33486050a6614d401587cd0b5e16f402b4035ab52493c4528887000212c43ee8aad2a0606cc36c81f103d20aac0a38ebb2042407c80a86c30e72197480c83471f8a5aac01a9010855707a40f8924f10b2218444384b10fba2ab4a8186d90b9a0da433191670d820d1c2db96ab0f9a00d41554347a49e2164ad488a510c21f7425885c70856038407e85ab2be201441a3834b06061ed4b6c43698db2197429986c300563b842d7836884e7009c27d4259804e487436c95a909621f749278861111a096442c86670cd21b043028533108200acb3c87cd2cae16f413984ce84b356a4927888d114a12c43ee8aad03661b6431e85050cc605cc12c81472032408480f87390a3d096625887dd155a493c283807d03e6026c07e82590b560144284911921fa153c79d450989123252283c507085648cc03b8af28a0f03f49a095f12cd648a2282c6d90cba0214299924f10c22164361802b04924d04ab340578b4a16a402b842a89f706cc27d42599eae014412c44fba74a13dc80e442b885603bc00e44f988f2163a27bcbcf17d62f5c0c08c1c805312bc00e80292e8913d60f881e90039139e218832089cb2fdc33d8bf885a3111416844e397ba19f461e442b8856007226fd4b70ddd135ea6c8a5525a24772247c77b117512262368c9308623222241c09b0c0a4f6c33244798f3a1e8401544778a66220c33444758d0219f4743446d886a10dc719443b8dde53a40a2428f851e190a215cf4b01a50aae3c5802a809b013412d40978556025a173c495172d03ae0f082e6805303ac014441f877a492a20ece9b0cf63a4220dc4370cfa0c82209c5350cd10b9e0eb801c824f53f424294ff03ba049c09582e72959101636789091139100e12995a882df003c471816f001e094ca2393a708c249b491f949f2b2e129c1a0c72d05331184a59818f24da000cb4c835484a7237c007416f801e238ca59800f24da129c61f88df07be48c4bf594d10812168c1a085a102de5b2439682df11521c0c2cc8265080a094a0b7c2472966003c91883df2cda05bcbf5926d0d861b2c2d084a711be4eac06a8403187e139c14c933304c90a66a598179053235c42518e268683100c00784a711be4eac0fb926d2fd648c4a5983df081259b4a688c3f26e60d04b9380c508be224c1658d311b0236640858a3e8813008c00b81b4853317446b78cad1c9a399c2048298881f32bc33e8e96881332b433e8e94880b17442e68e8a880708ac00742f9aa1651fc46f83df24620be4b36816b1d11029636e907701490ffe47091e487f7229c1fcc0bf1059) (ReplayFast.packedGroup 6 0x5b9c1608e9887330034a5a97611a52178437a89a5134e48844a483992dce1b6411a83ef023604740b3801d08d63a621ccd7610dc50dd6ba58399064d06c63dc974a801b00342f381b086af1b0c32e85c0829b1b740a641b1801a52d46708d73036232c41ab96951a523ef4b9789a712f22524bf488650f72116c714830b2e960a2caef83f71d3205e43df43579a520904728939109a20c94714865f1cd50c9676781a11da90afe7de868509a906c6bb58cb082f7597cba5414d8492048413885e10d860fa4a19410590ca0edc0398104801b05ec25d94b519c20afc00696952e5e269c4a483250d961ab469485e10246103412b85c10fe61fd406a814d28f2211c0d8432589760034b4a972f134a48841358269134e252415f817b069e52d467081351a5232c45e08a6b1d321b2412a825702ca0624005400d857e05ec19286cb1962178409182350b8214d40b38dc107160032192c2bf02f612eca5a8ce11a5232c472883571cd60c94081826b12aa48844a489a51be65cbc74c88d507ad0d5e25d843109aa1bdc4d343259ca252d4694835706e90afe0bd84bb294a0c94b4a972f134a48841358269020606ec6588e9d16da39ac22183b70d0e0afa1abc4bb1be618744a3432586ae05ec0918cb1064a3a747288703804a39aa192c5e10e0623541e383d71d3a394474c8df30d92062c2fd894b1b822774533832500e51c0e25d972f134a1876910826903761a1c6e04357a96a34a2148c23507dd05ee14884bb296a338469485e10db208d41f781030236047400e81670b52169c3dc85030a32016c30e805d1ca212b4b4a972f134a48841358cb11c521adc18583571cd6110c0bd461d89761c0c35686b51c523a641858df3031625344a5894912f627744d3974b0c3a0f3c26a4703897632c413589550def25246f9837487df1b642f0840d0b82148429a86f686eb0d9c74c4291897652d474e8d2919620dd473582912bea25549108949134a5cbc46a83d7289a39446f98e9886eb12ec5b68025244239444d296952e5d0a46a5a8ce1196234a425d8291095a289422183b710ca513414197e907e623540bc87b905165cbc4d3894912f20954ba586c906163882148c103296a338474e86d1196234a425d8e5108a20dd435183d711aa5cbc71485e105210f5e22883c707dd0a4643184bb048626944d3922104d206ec04c80d50b5251e41d987c90852045414888ba81332524a9e82510d6202621d9c5a928f20f8a1bac6d109763a642f08df30d92062c2fd8947129625246e0922113ba269c134972f037623541e3832500e610a416196d9005602c41d943258f921694465850306e90c764c3894904aa09441eb83d90d620c9418e89628e03261499046f782ce16a21b0c6d906c11bd6b97865111aa5134728436181ea091c2f0836114791bce3ec814c8dcb0c2c29195492e951b8e6b986bfab723a7202ac4b32902015235dc0b52c890db61c985ed2eba1fc41b6468787161a1a352c11d00391a4646296f8813f027c00e45e7a4fe35ca038c0b500e10e960dd823a8343118c1d241918322068400e42a78bce0a9a343c44d28211a169c88e508af71a642bd467fa8ce208a335cc45039a312a332c72b0c0d198e94e8c5e8cbf12e421883b115fe190a32dd3950249195e8f392030ab23dc220fc30f0992107a32ad7c10ce23d62329c5990ef616421cfc39f1579134e21984d32289194621b849509a9193e6ed8e070c87125c25c84d48c7f10dc92e44d383025002020c7a70742113c419883500821f3c03988b710b23f3426945778aee2e3a31dc9f70c73252407e46358d9a52aa317c4b9152918ae1cf8a4688db11b42334625a42218322c5c3150b1518866c285231af9187e2ec8e070c3710dc2334613886e15ba307c54f1529149e69f85271aa918366f285231c19182e24b84951bb5176625c8523152a376a254cd3f0a4635121bdc9f712920dea188c3b70996092492583110952595c2ec438d891612041fa437ba42a05e41414039889e0e3415e8039007a4d4c1bd94108507219414140a5aa160294a594605830a15922ffc4a714c117ae34f87368bcb4904a3f45d9888a2194b2a955900e604b489e45d5aa164c3ca5945bf9c2e35842dec4c1297516ee33e856e8643172c377420b897608a2101c4990d8e1b3c25d820b0dd60c84101832e8b731744a7845b791d21bba2daccb311ae32722d9ce5b1cfa38ec1f5c43307d504c636d81310a66171a170cce51bca37dc25b82e08b63377cb738cda8b070e4c2c145ada8324d722c7c2352cd916366f688d71bfd10961c48abc84cf0af4a5c84250376099c4b0458b89924ba22c1c7f126060e4c0918582820b0414ba440b7889e0e2c15e80b728a116266b088d71ae915b673681bb110e4cd46e14211886a275c6b5420b893208442b6951d128e082ca064211a42a12642b682112a39161e4118cd88b0b125c65b457f8d9e15fa2c1c5ed293116064f185568aff19f4954457d8482253ca6e437186e216fa2bdc5e72d3d15e662d86811ac915de24296f88907120c340867d1c3115d623a8ca50cf632a22b9ccb30cfa3a6a2b8c8df223d080e1018a0e85f34fc417c434d8d3e0d322b7c8d7177115b63638a708ad31b342b445218e5614821e0c49d078115ae337944e86bb075c1ae410f88b6043a174c4bb05d1))) (q (ReplayFast.packedGroup 6 0x3cc0cd8cfc81e712e4168845b03a221941518cd509c2450a05dd67b2fba394a027c0d10176013c60b8c2108b648fc5f78865095a12e446b8499160e13640bc89a707ee25e41458c0f06161974ba5404f817603440278e070ba2235c91f8cf10d8e373c90c92ab2d425f52027c4b9009e03cc0b18cfc81e7235c36392191bb5013e0278865247e12b422d84b90ba2235c672849706165cbc36e89a7135626b44698979120a268ca2687b90fb21f2415680f32e96204433683bb05161e3401595df1176220c370404f90ca12b422d84b911ae13441688b070d9a05e400783f707ea40340ee869b090a013a05dc0bb18425a4462140bb8176381cb488e2a8177034405d819f06d2394a0cfc0d10176067c46a84d10662003c72986cd0d8e376ca7b82d912921ee44d389f72fc2193c724842f0cde1ba42e485cd1c861e9435483c7107a0fe2198c6db0182394a0cfc4d1066a0cc400783691bb233ec29194b3135a067c4d1856b1c8d0ee64d1856a86630cd41b4833119f50da68f98cfc866b1b1c24c921b0842376418cc9a712920dccbd040bbad2a02ea16cc30b0ab502ee05d923f2d2234aa05dc45b097213443638499160e486c2108179135a3da44d183b90176003c36695bf0ad63f2c33685c92d2205246fa40bb88b63da41dc848510ca0fdc0ee869b009f08e402780ba85a3235c363849910a104fe366910f0cde30f2068c13f18fe034409f967b19110a7e3dc97e881a3034409f8bdd19121344432829f05a21b3400742d1895a197425c88d718ea125c18587310ab6214406a8c510d8a5804654429f90ca12b446b82490db6234cac887b918ea148c185855b135a31444d183530aea0ab209fc13f182e04fc0688c210972235c268967b2fd21ee414f800f0d9a19dc1f88c0f17de125c398910f01aa1b14b008c3c853f235c3fc84d12cf60ea412486db05a2564461584e3242226b4bbb85cb18721a5c864413f81a2235c2e8813f053e100c25887dd249e59ecadb84f1109227dc70189492dce15a4673817929510a7e09f80d11c0e174446b84d1049212b443297e90f720a7c00786772b6e15bc4fb8a01085e25e44d78dcf0c4a125cb90429f91ae5fa43dc85d104921b6c16895912faa0a7c4d589ad120a268c40682ad0fbe0d8c241429fae5e48446e3413f81a2235c25c813f080659ec366867707e2487467e413f81a2174446b84d1053e04fc00795b7140226bc2ec413f91ae092430f89ad1ff2268c09f8e48853f12e42e888d709a21b7c25688652fd21ee43ec87c9053e003c36686772b6e15bc1f88b1313f6280421784350fbe24144d788112e5e18343c68ce51e1657b403988bb0dba581494086aa853f235cbf487b90ba2092436d82d12b2218944d589ad120a268c40682ad0fbe0d8c2ba413b90d25c3a068c0d119665a4464440d1849204ec26580d1053e307c60a8445076e12b4432831106d2234c60687b9092e148caa4970c853f5a4461040d182760a7c72984cb09a211141db84ad10ca59ecbf495ed07e65d241d487d90f920cd418c80d100e64acc16c8fd487e31b1c53d429f89a2236c3e9969123e65f8cb3383c7119606cc24988592a06003c3668cfd1c920dac20c85c907f504ee09d8c4311b60a7a09dc3f11ca65a54b3d8e2b0b0626b44d184d10a3a003c36686770c6a56dc73686af027637fa2c1d2110a46378a28ec55f134e25246ff8e9129ee0d4c69543f18a3a160cb488e0123e65f7425b8ce707e237122c1c5830a3b235414fd69123e65f8c3e981b319fa392424488cb0832060c4559014827717240e384350c8626944d489e105ca192c10d851d02764ffc3ef829e8b075a442c18a01135e484429197dd1ba1160eb4884d10abe160c2b5943123e65f8c67a4583801e47cc46d97e3036640a402b81468abf1a04a66423d8bda160a0dec23d14c622fa0c9c1bd0326059a0eac1d51d6515762f094410d4a0562122c4cb048907d61d781f48aa3006c00b81fc875f15441d786568aa315442ae855f1ebd1a1680e900b04123c620fad7d11edd02ae04281f4814302ac050801c801b03dc0064007800e245a07bc0f70fba5d9a1b6c12306d903ce2569670801b0034002c7d311b6232c42c97e3078e17d466885a5017e03cc002882c877b0e84b7d4193877a064ca1743938db208d40b3407b91b60e4c3e985f5078e01ec465440d82461b64206457788aa129c42b88650aed19763dc88d28c3b237c9ad43e98bfa50621abc4cd023e092436e959f0bc20d5c0a6436f8be6541a006c36f00190e6686888c5219900360068e82863b0d8413042518db65642006cdfd296a3384006839904920fa4128811f063a5fa43ec861d0db6103230ec1ff099a0532206c40d0bcf1b0c30180e0863b3ef426681ff1a521bd44d389492dce187421a831d0bce391230ec4cd1cc2179e160814c863b090418e425187d20e6400694b519c2094415fd7e903d7048436e85e103d5094615f89a7129234a412884d581aa04842f084d484a309440c08e5089ab1b74bb381eb8b8a14842e041e7823e56f436e959f0bc217140f581e50b82059ca29971f0b4e144c0f344438996048436e82710bc217140f581e50b82059c290976687d35d8c1cc431d83020ec418e439987320034a5a83e8820b111408243e9aec21bd44d289a7244235cc69486bf1292) (q (ReplayFast.packedGroup 6 0x3fe4299824f08b61a6c04a96d1117606ec1ae842b043e204c12c85cb1f0a5e42127c035075212b443288d31d9a3fe43ec88470f9200ac46786d904c6093c8688d110a661b6411a925524b24c94b04801d0b4616842e585d121865afc2e08c2d043e017cb8a43fb8ba210121fcc4c1144e0d8c08187df04d625649108983134a1de202cc529016a289c2c8811d023601621e4c6c70d8a347a148c6d905210efe36c85e129450ee62e586cf006a443ca7184970206289c604434b839a207a153c8632bf1098e7038013ae2e004a130c67b0b9a1ba2043c61d0aed004eb3d801280b3144c00e40138026021c01980590d464824aef8fb7016654540dd95bb250a23546a28e1709760d2a02cc087006601646a284ad10ca59fc70b826104c6389a04ac69b10ca12b422d83b72096221c17e955907e6025445d426390ca12b446987d90f920ee2130c2a704c60984711437b82f22c1a130c4bb0ad60dec13043b98976116c34d8847073a22ec015877b2da206ec1a5d213244226941e4832b89321362130c66f0ad60cbc50081cd04c105ce10f88ba80b348fc0434013acf6021c22d803300260694aef86a3241221a47db9239046e028c5358173144a07f2009c0331a8a0164b48969507520a9c36783b910ca434400985d10656372466b84bb2f7d004e1dc8c1117c612ec0098b070c22304a195c6cf0dda28044d78823182253c4674405980663514043834b1b9e0674432810f04b60a0c561828b01aa1ee41958979134e016425f972f1c2d0ee670a8cef03f23052153c6c70d8a33b2131c3c9054e33b2130c9af00b1004e25d86cf07e203cc00983c8833312cc18e40879c0e5c5c043413b893e3dd409d4087ad2a31fcb488033010e59ec6a2826119e21b1c10181990cee1a0470983bf1c1d098636783b904060f241318cec810f00cc04384ab04c24184b3d8d4507f21b1433e819887f338446e68823134a0d8491097b31c3d0666367967b0dd628044d78e171046373a043c4ab243a4e84992825f0752055486a88652fd243443e496090b42168c861805f2192120c0cc88470a6213e202fc74700be22c445688972182432c00085531072290c42790ad1456020c04392cd209e27c4862405980b238221fac49707df1b1499543b99a8231dc70883b90d9e15021e4c82319ad0ee663b8dc91c222ecc67440599046371a019c0591c0e5c5c019417593c653da019c0590066385a02cc1752b66016219dc6c7067505d60ba93f100b301640198e3a86e34c3c20496c682eb01640198e3b0e4e0ee401980591c76131c12484a711be000c39283ef0dba176c29586c32afa0dc41e484911d9605d21f7c0590772322461080331c76129c46f84c71c861a0404883c9157a13a406182df1ea50f262639661074d0ef64438924877300cc02c88e31c7501fe03f94fa86d31a5c220435b93ee15aa19dc5d114890cd66ee8bb31ca90a7622c835a83b318a4361405980b2074402c93f100b200cc61881d9053a59ec6f641d9a7e248fc688405983b200cc02c84a11a2230c425696912cf65fa474283a90ba25822198c5332e550576a3f815d04bd01660ec969500b1052604885cd02890166019969106620cd42568059080630fc1298df901af234418587b90ab5016619881490d8e56fc4fb894900b2127ca7b825517ba060c61e405986620524adf89f712921b74124833b01ae32cc74d80591bfd0cee6078bdd187a016602c81ac81af1b7412485d101ae327463a84c7035a493c06a933d2cb253aa06bc6dd04921b0c2fc967b0ba256fc4fd890513ee276c4a489f513c21b3436382411bee2cb40c18a5b2dca159430b80d708de212434197b906761ee4589433b8e8e17ec3f187e10b36267450a8a0906761f0441c88111c5a192219ac33102921b74363886f250a094cadf89f712920cd424f94f704aa30c40bc84c7087e23ea19ac86f249e0f7c6f64149866a12b44379285249e094c1b486cd02910da633b8675069a31c219ac6df2e2e13fa0a4c6dd04921b0c300866d029217242ed94f117b10cc636e8249049f3fe401a86c7095a1b0c2fc824f1bfe37dc6078c751bda13f42e881830dde27dc4ed82bf8c320a7e42488df119d093e14f824f19662f742e88ac729ed093e185849f0d8e093c61e8bb3030625344a5894912f627744fb86170c321bbc28188490b925ee41e485a6849f00d412782d929ee1ee44a489f70dde157c2e485d11d2216a42d29709144d0a7e271829d853e0b620a6c6770cde32a2027c8d71ca500ce02781d100660afc02794b519f900ce15f804f0066235446b8e530bea1f4c1de8d9280670cc424c86c7057e013c0198c891c9e18d44f1829c806704842f086dd0b8a092401981cb088611f40a64331809e0c4636d81210bc2170411a853507de059c6684199862219dc33e8e1e82e735440cc81730c6d0c4663d866f18f900ce3f68acb017e00cc28b85a485c319ec19042d18d020c8215fc1d9009d0a9e1dc89ac82f725e40bd42a3892e5c420ecd691057d032e06594c683a717d442241d1aede048436e93c503a607642f085c102ce17141539452833f3fe400740f3afca0fc4887849717c1034633797fa817731d47fc82e0809f013c05d967b184102ee027840301a202ec70386cd2d12074418897d51c560b4467840bb88061b3425c80bb05a2) (ReplayFast.packedGroup 6 0x2f742378574809311ac1e182f3095a219446987c9020a5c5c09d93a100920842114c6c51cf9012611480491cc61b3c3308a01135e208c6f240498d9e0122114ce5b0d9e29dc91089f50cc239f2108c3f3274208a4be28d611ad60844330422987e64e846b08d55086a35d41f98d6b0cfa15bc18e8bfa827711ac1e182f3095a219446987c9020a5c5c1f9813b0d9e0cd40fb82af0772080c1148d0319b65ecc9118822845312ec0e18229086a125c828845919890ee672d8d1114ee48844fa86c728625fd4340834d1ce10abe36783b904060abc3308d2087731b3c36f84ff04b20abc3754335827611ac1e182f3095a219446987c9020a5c5c423802b008a1b3c15786611cfa080c0248d00855f27d44fb8a01244225244d78a77055e208c2d842af866a33fa09dc46b07860bcc256886511a61f24082971707e604ec6b082111ae250c46614211940226bc293413b88d60f0c17984ad10ca234c3e481052e2e0fcc423802b0276536c6618d5505d20114108413b88d612b443288d30f92211c01583c305e60414b8b83f3027601143308d6a827728044d7813b1a6e34e41578cb6827728044d789f71292120c65d83b90d8e04ea241c2e92e5d0c5624f963f2a79046618a811901d2034a237c123144d11ae38d871d0de502ee25f80ba867b0cf45134155a64a055222bc5db0b2d0cf636c833c82eb05d42ab444588ae27da221d7c10caa19c442990f484a30924128443f89161204215d79d2c41028605084198a5e589a203c49f0d8e09521abc1e706ad0fce1e1927f05e5021e22a88df010d0bceb8b82f2868b047408d816708d60072179d6912cf601443668263006612b41798865068a130420385b508560edc222828307e605e414584190cde32a464e9743160e1ee43728c4888331064628442b8b6a13046288c9d093213644d2922116da324a20cc5b507e23272209c6cd0d8a19bc19781cd0cd60fc464544078982219425686cd0cee0714adc969511a60cbc4ab9221289a1ee435786c705ca240c4fa84ef0c961bbc4388407076e111414183f30d2205e414582170a92104c2f58d188827130433b81c5065e1b1436382590dca337a203c6cd1a22012468343458b120d1462d43f98b1201746b084b900f90d1636686771ac212e41f88cc285e7014413182f3068a3c2c1fc8ca909825a542b58a01135e3274b978c7487f30d14785826305e61304b4a80510b7a56e43629221134a39f4b978df6868b098c17984c12d2a01441a2839b274232a21cdc6c50cde0e6a1a2c26305e61304b4a80510d9a16f4adc93a10d8a48844d28e7d00925cbc6ef42f3a89a5a5443297e90f7212b4028826300664e8417983b7088a0fcc1458d610dca34fa179c03304c60d1420383a905e60fe21a2c6cd06890fe633b83f91ac2355421a961f2421101e13180330d9a101c1a2c3450cde315a203c0330c7a07dc36f867707f241fc84186ab112e22b429d9085210220e439d8a87109d0fe60e38d54877335645d98cba87371b34375832f140207344d78c8b104631ba1a2cc5518a6315c25c8344810f03141cd808687331304a90829d8d8e093e3628d2082f71e6c40d88210f6e00aa028d71700a10586081829081e7130436780f2819b0354af940bb8d8a033204ac07901ea104a028d69100a1016634c805880fb443c1f8858480bb1b1c3628cbe80a35a54028800f04c600cc6b8805d1d01017e91095eb2425017626084ad10ca59ec46987b900ba349c1018499160e13640bc8caf1bf2269c22d830b02f50176830923f081e01743628e9680bb4cac24b8df880a300cc13180511d0a35d402e86cf095a2194b3d88d3119e1f643e4839d00fa116c34d8095088622ec1d4805f085642b400090c103f2101c614407d895a219446987d9108e1f2401580450db208d4b3d86cf097201f42f082910206047408d826b02ce007491085a700b6269428991610506148cab580ba80fb1b3c02f81f904062f6a02fcbed1572338a02ec033063a0174255886511a61f643e4839d108e00ac3dc88cf2cf65c1c1d49259264a58241cc85a10b46055436c85332186170402f807c80bb12ac43288d30fb21f241ce88470056116c34d835d11761decb68405184c600cc12780510d9e0fe442384ad10ca59ec46987d90f920e74015853300ba116c34d844311760ea43cf8777043e4314864972b0a9a5af4798405d895a219446987c9108e1f6401580452cf61b3c1fc805d0d8e1b14690831d075258242e585d118650176256886511a61f2442387d9005614cc022839d2cf61b3c1fc84b907f601740b085e105225afc081881329c654dc33697ec82c34e94079405d863a0ea49d283b92c11014642384ad10ca59ec46988cf0fb21f2401584190db217841488533046a5afc08e811b2db2059c00e85a700b6017402883f7053a320c0b04419895a219446987d9108e1f24015967b0752011420c8d6b0d8a2fec661921b1a7d10663dc92592c1203542e8873117e1093e01982631ac2093c21f8443083101662f080588887116c80685e110ca0a4408e811b0322059c00e83f700ba169a21fc8690bfa1a3c319850305b5106626085e10db20a4418e82350206047408d82592a42059c00e8c950a26169a18ec4ab0639093e0198d6104c600d41d48847095a219446988cf0fb21f24766839d0056))))) (q (q (q (ReplayFast.packedGroup 6 0x486c71140a3813a015c05086c71bee486425b96371cc5028602b81d118790276690805783a2015c05086c5002602744a68949125227dc2b580af093a49fc05180c12ba656f46188ded0206037419d814109ba3a142e6808b1cea369c34c85290f52115a060c00f04a65d6a051c013013a25244fb856b015e12744a382410d8a030436d95d31c2e30c46f68e5b06160ec425e89990d6e16e40518e84818312746fc8e2704a630fc734830b1df60ec425e857c815f38ecae98e4e8143015c0e8927f09a200cc6f9894913ee15ac00786db134e0b9c0c584990c1a56f408180a10842373c19d80a31c5502862a58b06813b37cc61095c71bb5015e02b93f11a21015e36e923724fe00cc02b86b70d723394683865f19e1015e93f80330142125426881d117de13644d689a3013a003c362885104c2015a051c8db0181015e68c80571a55027636286cd0cde0272050c4b919e1027624a910e80fb1134a5c405f813a1b642f3837c8027028436286c700fa0f0c02f803300260114b8b80a31986067412d810f28c6035414582a31ab1028e65b94631a7502861e1805f00a2028c33780452e2e028403e8033002635acaef974305161ee43728d6081470f0cb8b80a100fa017c02886cd0066004c3758a01135e148c6b040a180fa0f0c02f80331a7d01f6022923f2e2e028403e86c70d8a33940228d210d4603ca03ec07d0786017c02880132e2e028c057866f0cda0284079c3c300be004c26080510d9a01146908351034a06ec1349221134a148c688407d8786017c02880132e2e028c057866f008a01f4512828302f25ef44a489a70a4639f203ec0a3093e0f0c02f805100265c5c057866f0cda0c2c05088650982011422d86cd00fa577c1a89743034a0a2c3dc81bb04d225544bc832880fb127c18584c100fa148c58389a702f225e419a83f680fb01f472a40af89821b3419786eb039a27dc5008949135e148c68897bd02f20a0c72d40a38786017c02880a30cea011405796031be102be31e8190814733941e1805f00a21b3437589f71292004c260832f039a5c5c6f2828302f248546f640a1ae2e0f0c02f80510d9a00cc00980450146028436386c506ca337a050d6910786017c028863d2e2e011401980a301e619bc08c886508b6004c0ff83a9218243443848a33132e02841fe8438814302bc68580a11a0102be260827b093e04fc05741198232302c0fc8cde81e75c5c1e1805f00a21b34009977b0dd60ddc4fb8283129203cc0bc8c072f7a2f9a1bbc4c10d9a5dec375832f140207344d78c230a463012151c5232a920a8a1b2c6c504b22ae45f5433585160dd213dc3652c810696059951480bf011402f927f014729ac51281a508b61a8c2f183510c0248e411b80a303f9087e50089af090502865b69221134a120a03ec4bf039a108c73e405f808a48fc03e927f00be34fa03ec07d00be02840c8cdf70cde37e208ccde70cde37a2050c07d00be011422d866d1bee19ec08c407d80be3394367927f008a1b1c3758a01135e037c03e8499049901f602f97171bd9017eb48805f00fa49fc661407da4fe017c02e8045093e037c05082e900fa19b40c8827b095a219446987c908d6011406f82e92432116c58381791ed20e3424283bb0056087c45d877f07b60dfc0918bfa84f7011422d8118832319ec6b4823f0b963f2a03ed27f008a037c17481912f8a01f20c8c0450d36211c268886508b612b423588d30f9200ac1ce88bb0eee1e7c3be843f2df212142468377081a0eb2050c05f24fe5c5c6b0405fad22028402f8d21008a34ac36284bb092e1b3cb97885126562694337867b2442484c13581bb020604465f78d270af6346202fc0a1008a116c02f40df88b612b40c8828280bf12ec367972f07e22c1c4d2866d02f2017a06dc1f90d8e12ec367972f160e26944d392211292484c135953d00d2059406f80db031a044448f892e81430284022974d1a210286050827b2e2e39ea13dc6cf008a16e405784531cf902beb8b8c2e8143011405080af1886114c742417388f222ea057c6cf29e25c5c13d40a1866a19ec337866d008a1b3c2dc80a1015d04664238865095a11ac46987c900560e740b940a188a621942568e811cea11ac08c88d3201a211c3e4802b08f20282057c865095a011461f900d108e5c5c616846b11a61f2401584790a6602bc22b4335808a116c36386cf29e61bac4fb89492f7a05e47b482830776011419a84530d9e1bac4fa922110ca011422d84ad1cb611ac46984bf16da1f241978e8100560e740dd869b091e19a219ad71718610c76365945c855f1b642e085291ce909ee2e88e84849b0ba426c40af815e02745134211839a159a0c8c3b72dc60644126858a834f0e14187827a808b59ec0224195829a103a09dc5cd02e90116b488044820b19f49954049897e324a022d69510ca12b41e182f32e2e11ac46987c9020a012402293a10276065464e84bb195e0e6c65441959c3606540d383c305e6211c015809d0a661b6407085c682770fcc62d4045809211ac1e182f3095a219446987c9020a5c5c1f98c5b008a32cc64e813b0422312c97585cb069a3232108ccaf0cfe31d209dcc9d097632bc2098ca8808b0f0c17983f32e2e11ac256886511a61f240248c5b108e00ac64e8045195212ec36786c518ea314424b81f9221e) (q (ReplayFast.packedGroup 6 0x2144695400997de001e00497e3000d0056be28d711a8a359433a80a2800f036c03d802f002a04d402080b10d9e1b1c37589f71292004c5938dd31b920f4cbec84c1007e5484197810d000d02c6017804100121b3c36386eb13ee252420381792a7a035403d85e12ece02b40588521286501ee03d80db802a002404e83671d0219d473a407b8012005401780410d8e1b3c3758ded0bc227dc4a486c7080e54f40bc80d528f201ec056c6a328e101ee35e86c1026d010600a8d10805f005402b8d60802b002400a8101005e01040ef8e9e808319b433a85e11d2202d428795f3066e16440748521016201ea017c101005e0054004804101b6044409585f3015a37e2095cdf10b960a2206dc009002a00bc08080410d8e208c4d389492f4203544d2922112f212ec58392eb0b96172424c81ff0026036c880812b06ce3a32095d10124262db4322830b1c86397c1ba845110c60ecc1e683d523b5010602082911a4d04060178015001204040ff834f01b60b046fc81118cea02746f840db89321b1c25d86cf0c1204d406d8823160e26944d3818702fa48844a48979242609acbd0800b050209f41ba4101802a00241608d27008319d404e8d18805f0054004802f00ae0a446b88057008103264d380d5013101a602b8d3e805f00540048057032200bc02b82c1067e010633a809d1ac900be24c86c7160e05e4336886326be18dc8be97c50d7a1b0428b8fcb0b9204da00ac009005e005402086c71a55010600a86c7008201a406486ef0b96027466e40c9892a12ec4a04069802a1b1c02084bb2e5e09bc4d286ef244217242e59213037601a203dd7310a5a01aa034c1350222346401280b50a1e1a84af98d070b2214b40c940418026161c4d689a30dde172c04e8cf2802b182436786eb140226bc4fb894909760cbca7181ff1046068c03480130b0e2c8c90a97a1007e05940c680c9002900be00480410b9201ec02b8d65016a143c35083370ca616443e482b3005e02c4319407b80ae01042e58d748083015c02086c7198501063778a01135e27dc4a480570026178409f8cc3242a5e8406a85a7263e42741e684668013002473e8041001219ec33785e100f6289c740407b855e39c2020c00904b2004c02b81a4801300240e58101025601ec0598df70d8e1b3c6f98949134e27dc17386ed0b92004c6f280411af902ce0098dda80f704ac059815b0932090c03d8e230a46269c1b9809882b7126436386cf002637cc4a389492442269c4fb92132a3a0b9c37681bb085e17240ad8621008218320adc8db047a132456e836c816704ac0098e490ff212ec3678135002602cc33d815b0a460c2c4d292eb160e175c910897f02fe06244ea89d3242609ac50f8069021a0ce413f87150e261f941ac415b80f6098a059c4990d8e12ec3678539065e1bac21781bb13ee252412a8179047202cc6c9413388620842095c24f1a421b3c09586eb002619ec68c8cd528b602d498f826c825705042fa8013140226bc173819c8203072c004812b03a604cc0808df68267072c095800903a6040474d81cb025600240e9810109321b1c25d86cf026a004c41189a5134e4bac5839221129217242e58179030e05f4909826b04ae06ec06a8bab00160d3c09980b502b6068411c4101897604020e9c0131c92074c25d80130cde19ec5838133144e393a0e9c4990d8e12ec3678539065e1bac21781bb13ee2524a0e8254825734840e5812b03a6125425d81350cde19ec26c89a52442484c0dd811084df12ec50089af2e5d074e0098cf50cde19ec67b8a2719e504ae02b812b049e068a0e5c1cb00ae09bc0e98d6b00ae37cc337867b1292269c13d8283892a136213dc33f144e35920e9ccbf0cde19ec0e9426f80263524337867b1a96289c6a341cb80ae04fc0e5819103ab153c583818b1ad5074e65e8a271981072e02b805d198635ac6f98949134e27dc17395bf0dd635c4be68d5507164f520ceccd51a0e010646d80408323015c6614009800a00243368057002606440ce8259034b536c31d86ea833b19b40ce86cf09760fc433681a30d8a0f242e586a91a25068e24a932a833b015c6ba85cb0d5235920c8c0130012064471c85cb0d5238d20c8c66d00ae04ac3638499265604fa095c01319ea33641fa8cb8801319b400485f50dde27dc4a48191025609640ce8df307a603546d080b30742056a0cec1d3199104ae33686ef140226bc24a978d0cda1bbc4fb80570256074c65a4191802600240c885f5108a36220c8c057027e4bac0a0c01319f904fe0098d4e801319b400986ef13ee252407e85e10cda00243778a01135e27dc02b84952f1a04ac6614009802638ec09a866d0dde27d491080571fba445c44b88ad1162228c34d86a90002443486d91132f8a20e439d884f145648bc966891f0012484c4218771216a4e6487d400987f20022095c9491be635aa08cc89711220f1c1f188ca821f1144b1184c903aa0072079ccf3183653dc6ea40c1acba00ca057c0b90f560c0c93e8594814f13c42ce81ca80af015c36e824910c61b0c0578601060a029c09580c108fa072a060d22908fa121c27885a101a502be0d1851922f9028e25c83f0814309041a784d108620c9432f409d8d4602d41b7850f0be6194c3ec826e80af058c02b809d27e239f204ec09d0d8e015c05180a11bee) (ReplayFast.packedGroup 6 0x170cb938019036e5bc2066c0130b921674373828f13ee252407940b585d6298ca608551046502c600388df094e1184396407197fa331c2dc8d9080bb01c402e80070c3a36e202ec05d0cf6033405880b5000e1184a13861d096a36c435d81bb19aa034e36797f31be5033600380570c3a34d2058c0070162017205ac007002618746c940b18c3a001c02b8013094e298403587c6815b1ad456c40a38d9e1114375409588c25ac202ec05d000e237c34d911e80bb0174038d47d000d01ae23080710d5202d4bb6823b02d607f202ec007094e015c0ff801308c2509c46f861d14c2525c25a92652f8a3bdc88f90e91df642ac354805d00d60f341e79029226e5db48a593d1114e0b2c049d0f91e86449c28f90be80d7098c67e830b0d8e127c19786eb13ea26642008e3280bb01746a786eb078a27dca448d2c8013357c6ac82e11aad001e0358ded000e47cc004407baca6003a004c07b00ae01aca6d8009000e12cca318093014639ec36282610ad64c14739800f0cda14a41ae86d908ee0254b6840a3a8c6174411486ec812701ac74280ad00f601ac004800700ae028c00794db13ea4884b238e170d36024c3e49678814701ec056805700d6536c003801313ea48845b685d12c8e27dc4bc94631cfa38ec70b8e5b0cde126c22880b108e6028c424856902f2096c06a80fb01da0c9c08783cd023222348ec40b193ea4884b238e1716da396c264845128c639f433786c50ba2207c13581bb02062b74b9d80b1109221842b480e102f20c5c12d807301f6043a058c4c913ee25e456180a30fb21f2418480e10d1200aa056c05700d63582051cac30f725184196409581ce2234047407b80d60024618406b800e518c02b806b00f6025469f86cf000e004c8f980a324422694bc684951bb2375c2e88a9a8147001c02b800900d601ec04a8d3f09761b3cb23826b020602b4051800e815b1a6c5138093039e1f242d296790b92372c4788dcc814715ac6fb409580d6015c50089af1a7e004c305978c80f701ac0048c0e80d701ec25d86cf0012001c00980550966518c04a8823134a4884909826b0376040c035800f0d361b640498477144e023c11a87c901ce073c44685ab05f65b42035c6cf0976208c4d2922104d6040c4d689a3135624145b6856b092e1b3ca70946323e612ec7118e631d365cec2e882ad10a219d474385db25f6043c1cb8885057a02e40354095800e518c2598009012a003c34d835d0db2024c23b808f046a1f24073888d013f1fbcb6881cf0a6a0d542d54095800e518c03d8009104626b44d1856b187901ee004800700ae47cc5fd809500f617446ba4095a8c635aa049c2470db20d7423b86c3011e180c0f4407b80ae002400391f30026015403d8d650bb634d423187ab01725eb418183070a520ea400782bd043e15aa03dc057000e47cc0048bfb1aea004c6a7849705c219ec4fb8a010ade25e44d7972f0952093469a8473057a01ec17e800f0ad205e41e6949304b501ee42483cf03622b0a035c4b308c6039c1a1830280130024003401581a6027c0ac4009aefe1204a57818f2cee03d4ae185e1288215740df8094800f00240038047000a00260048e85001200546f6403f8bc20d1200ac015000e040c19d807b001230c408e811b0bc201ac01f407b801237b400a8009000e040c19d8c3100ae001c00481030246004ca6d8d6100b209ac31c895480b3130470b40478bbe2602020c23500b100566888009802a00243678047000d005600a800900ae010403d8bf080830054003805701265c140048cd10081024e034801500121b1c02b80130126269c4d6894913465e84a6e851101aa2fe405186ed0b9244045fb83670602003a051c3672f89024e0498057002a0024003810301460cac5fd8d3505d21734aff8d6481471b1c05189f70dda1bbcbe285df0fe20d9cb6092ab09c9028e363894929ba2fea049c057002a0024020c04117f500560048007002a1b3c023c103097609ac91089a5065500fe1a2860101590056004800700ae34fc09186c700ae004c2a7972f134e2524bd080d51a9e07540238367002900be2ef87d311b65a3c465882d078e1d74240885902f500260c886cf000e040c25d826b2442269400982830b0d001e0048ded00ae002401f94db0bbe00bc003809329e653c42e682af001e19bcbf18e7c8127001c004802f007e004c60c8cd12fc65a3c46d8c2f14de062c814403f801237b401786c70012001c04986cf18625374a7985b929e2251c2e485cd244239cc513800f0cde2db473d8e592a0e00fc1eb4093805e002402b80071abe2fd4a6d85b8805f3444004c009005e07e402b80931a7e07e436392190a9e0ba43f894d31a69024e02b804100f707e469f40418d8e48640fc854f05d235d469a85b9057a0bf4be2402f805e002402084bb09321b1c18c84d8808300bc0048007181e004c61084bb0d8e310c41189a725d62c1c4a485cb03165e8461c80cd187900be003805717f50026672802f00121b14bf18d20801306440038009104626949109213135a268c367849729c200bc25d80130df6443c2e68cfd19e234641f6800f0ad600943228d211a0e00040498816805f33940038009032200bc3628823028226b44d18d2b1a420ab41b3800f004a19d46838d1907ae0cdc01fc8c7069900be24b84bb0d9e))) (q (ReplayFast.packedGroup 6 0x10740b38df301a65d9c2d3894b03761f2428189dd073a185c2fc8666802304c4043800511aa0f0c00885b50bc2033436c823502ce169c28182db1cfa4ac436281850cfa096c688950d129627741498617109217e497188ce816f39d401b8e7c8023021c00288d50d360f1ca5a8d1103a2033436c83670b12536c11a8e7d02ce37ccbb389470f9248841ce80a10cce11dc00840a18376078c13484bf1cb50276bb78087800a013c1c3406b8d8e0b8a027c8d500d64e1c02788d7026252d402788d71a22001436688d50142218c461809d0b6a0f1c3e48677010e4d2472d85cb101201cc73a81150d3e11e488c409d91aa001405094b5009e235c68886c700d649fc2c4809d07ae39d472d86750b9612fc1a540a1a96a013c46b8d11000a01ac3668e7d0cde02842da80872692396c2e58e75016e369a050d4b5009e235c6888e7d0cde0f0c46a8152809f52d40028d2b0142011402785b52a1a251c910806b02b65ecc08885888143001403588d502ba013c06f9285296a001469580a10b123a1474d817b1cd9013e0278e3882bb001403588d502ba49fc2c483d71d0a39b41af88711b86118c46c415da96a0014695806b0d9a02842c48e8509763a6c069817b1be606ec7368947244209ac08186871b85028693f806b80d601a405094b511aa129c1ef815d04c600cc67e8c891c92353c0c184c12eb204da0aec0a1094e23549d5806b01420f7c0a684a7296a23540bf8189010e05747314189a96a0284035817f07be324c65495b32ee2316a0bfc3df18a2341c690857f1986131c1cf8cd482bb5d6432640878d8e0572035c0a111aa5d6c0bf80a1296a18f40c48033284e0f7c04384b500d639247198cfd1a9e390c364866f039a172c40f4189814223540bf9363296a18f41e195b307be01ac3668d3519aa06247318e5f0b960f2a0c4d7711b7105fe46a80a12eb623540509363000a52d40bf80871ca505fe9f88cd307be34cc6db97711b39028600294b50d9a2354050806902fe235c68886c7193a385c71d95a90cee4d24939858d100e358418584d5062905fe0508069000a52d40ad8d2b0d8e38ac2da804f09720b8a0aec6770281028600294b502ba235c7158d2b01423a6c08385fb0cde1b1c36688d51be6062c4a6894b129225ec4ee89f70c2e1ba428185c92b52169c2d285450b1905eebb88107ad2a013a050d4b5000a235c69588d5250a041c027858d07ae028473641658cde19320aec8d502b605741eb94b51a22235473e866f2d2a04c40a9c0d10c9a172c42481531ce905760ad80051c2e07442c494b51a221b1c46a8e5b16da25544a4897902ba4a140838863118651d471d858d0f72124cbec830b0bc202746d383291cea118c1e683d50b9647520aece5b16da25544a4969501f9034668886c70d9a39f406880fc82b70014742415988fe5f2a0aac427085211fc16180e682a75a146d34141838e134a09fd1c12732468a09bc6c527e904c6b4a8e3a82430decafc40a78492001431e81210dba49fcada93c506f207ac7a786c308fa1cac05383e6825719dc36686eb140226bc30785be823b2a2c6888a691985046607b800681d73a6c0c58e52812b03ac04a411183a20d5a087c6c504c1006e36e801a821b4e840aa41018d925b7a079c4a502b903a633683ae81b71fd4098405989760162066c11d077d02d6125841e8167237c32d409383fe0112034c3c305e501461e1805080b723541a140578d8a143200dc1a902a5006646b8850800f001c1ef801b0032024c0348df500b6001c049801900d2302c02b8d3b19be1b1c1fd974d1b99024e00d805d80d2016c02e4069803201a2038c49d00e1017600c86c500ba02cc0038013284e13140348093019a02d41fd84050b9a37ba05accd7016a372a066cbe1181202d624e867b00e101a6003861d1af901760348019800e006402e88e300b5006600388e3003202d402b80cd0d9e34842dc8e9a819b32fc6b4823f0b7102d600c805d187902c61e783cd0ad1006600d801900ba001c0098092815f237c2538003078e23443e4879d06d1024e04988df0d521184253942714c21cb426280b924c61eac37881bd06065db4984409391be1aa423084a700aa4964a41946b14c21cb426285a3015d01c6362818b0145006602e80190cde01c40b78007094a118400988df00aa0c7c1a04071800e015c02e801911c619ec61c8d650d9e34642dc841c8033017400c91f300b7001c46f801300aa129423083408033006400dc8e3000d006600c8571000d00660039447000e006402b80710126016c46f84a708c2441434d86c509a207fca1390e91df63bdc89390ab096a5f141e2843d079e1bac814913713ee08b48a589492912006c6f98cea80b71e7c001401b86065e641474017a87a006c00b805b2de1024e00388df03fe004c98f82d505d60bb40494071800e237c253846100ba1cb200cc6c50032001c02e88df00061c94253846100ae004c038910509f61e7c44188850efe482c05880cd241a200c720407180265f3403840b189f61e7c3c2920b019a151c8fd4019800e237c36294170026015c02e869b000e237c2538461016244141318a6119fa03342e4830b0006234446787b9016a00649ab85a701aa0c52066c2631a9e101461040198f3e1c8c02b869b2f8a001c2308013060649f416296d9019a) (q (ReplayFast.packedGroup 6 0x17dc44196871ac9013e46a808901a617fc001879f094e1eec22f804d07be013c2e880a90d8a19f42bf84cf1c1902a61218e231cc6227426080a9076210cc4aa88011e0e5222027c0890bfe007c02783df01af007c74d40d38022005c17c8d35017a01342e880890006235400b94d11092004423486c5030a19f42bf860500ae133c6cf816f1b0a112c05782c91b6206ec90f40bd803e370a044c04d0112129c46a80d30f7631fc00b8395029e1b141ef801f1966174462d80a9099e1f7c2ba8363032902b634b8418809b0f0c00b831b00aa2354a68884907be129c044801101ca047c0c28003015a117c1ca87bb0f3e2fec2bf8c2b182e130c44282c309820554181813700ee013461f80af01790086008801f1885005e46a8017260e04ec67280d707be235400b9307027637dc33e84a7119e2124010845f003e1274a86816522f225246fc86b513ee02bc1b5810f0ba237ba09dc4a711aa035c467884911a21ee400183df018a008400b845f0f76056c33e813b02a2330c263815d0ba2181402b8d27110602bc68c85f7012210cc10b8d07037605520aec01f1a5505461ef8021094e235400b87bb01ae23443dc815b119e212422f80dd29ee0b640b2894d02a224a40a4413b87be035c062801708be0f0c04481b30bfe40542198d0707be035c0628021094e23544678849002e117c27584b50f7623443dc815b026e1b3c33e82d9027605420adcd2105b2388a06bc4a711aa005c3dd8089260e00846288c7501ae31fa00bc01702af1c9c6be415381122354ad48c74829f0f7c0448ca881a70224636401786360f7c1e180890366129c00f801111aa1cb4217801705be031480e867d1b7103160c081851a41005e04485ff07be129c46a8c512eb2005a010c3df094e02241e1801111aa03945f797e509ee047c33e950d0e4e000c4a588cf13ba21240b282930c3230fc28185f90d6a02b49a4845f0b9203142d385330db200849b586c2815b00446004089803e0f0c00888d5029e5d34056801f07be348436293f108c202246958cf119861744267850b0cde02bc69340ada7e20f7c23084a7003e004446a8727000623441e387c9119e21240568df702ca37e434d839d09f622f41d3877b09d219a425a81bb01a634fa056c4a711aa233c42488d10f720f7c230808905b253dc4a5894913ba27dc711816502a2043c33d80ac82a338740578e268113007c00883c311aa02240a7d483282e51aca8584c5274e1d64077c299074d02260088461094e235404491051801037e0088c0e811300445f793f117f60f7c0728089037600441ef80e5094e235400188cf1092059461f869b08ed022628d80d2805f1fc4017401f803e23546a983c710b20224017407b8d9a32ba00fc3e5003d01ae68881651cf9007e46a801f00d64794678406b81be01ac00f8dcf11aa1b1ca6e894b129226244d3807b18fe10dc32881811aa611c418640158862005203dc06b11c6007c00888d51aa65f8c4248e232a2205940778e0c80d7238c70b801f803e238c0a7807b1bda339463a84b900d5053e03d8ce511c637b400888d51aa65f8c4248df72a2205946f280ef81de003a03dc0df002223546a983c710b200ac03d814f198501ee46a80df11c600ac6a9885910920f1cbf1801100f6053e02380bf2e0101ee6b58165008e02fc03d402b9aa62164b338481078e5f8c3e986cf113a02a44aa92210fbe25244fa97db29ee00ac690879b021e20b42f88d18821753746f98df681d71b342e686750dd1037e085801111aa479447187d31aa603acbf0884901ca0594007814f2a06037a0a7d5111861052e22880731179047e0088bdc82170044be188d523ca238c3e98d5317f65f84424886110b2016407280eb02ca37cc0078947244209ac08180bf2ca503ae0088bee81cb004461e40df802230aa054c89d02161304380409d8cee1b349a4409590920592043c495086e0d1a00ac4952e71004600888d526b60052027c57f1cd9005600888d5012a03140088015009e021a04ac011002a11546c94087871e01446c940178a12324a00ac011094e2354043801528fa0f7c04e9387002e13b425a84c719aa34d4be682910d8e02a40818506802f004446a9387094e021c00a88cf078656a41e382a907be51f40d98003013a361466a82410d8e127400b84eb015e12d426397d32f9a025445380a92fb240548078ebd203e251c4a483c513ee2664374830b101235ea054c1810316319204ad09f0666407200bc8a911560a440a7814b03665cf4be99119203a442c79d8561028d005600883df094e021c46a941708c2509c9f8869b0892121c25a8095000623440578883117a1decb6881bb03ae07840b38015002e2bcc69a8cd501a636a200ac0a902ae052c00a4095aa1649640728151012902764718010810f004402788d5094e021c0228e4f195e51f469388cf2a1a21244a58989078239a43158dbe810f004402788d526c636fa020ccd1019a0e4a008c0050022041c04381990022001402085b5086e2354ad4858d11ae021c695950d128e252491089a70c8638ac04e8589242657042b6409daa1a252c4c486c707861b6c266811f2b7a09e473681bb0782134c424866d07d215ca020c8d5078e0f0c00888d7010e001434d94b5013a34ac2c486c70976178406686d906ce010411a8e9b01d6) (ReplayFast.packedGroup 6 0x868f98017802e35d400880510806001c01080e7002e35c469f840b0ba2004466186c70b6e00dc2bc40518042005c008805101ca353a028c0170042039c2e8801100a2316c33b86ef140226bc30780ee80a3037c010c0110042100c003805101ce174400b8d6b1a9e34fc62d86c50cfa126c2db81850dde330c4fb8a01130e26bc3078d6111be17fca688d55109214da010c0d1002e039c36685d11ad6353c362866f01d600846b08cc300ce316c189860481df0f7c6b040eb8a9e0062073cbfb002f034400b40e5844a004a068c011017f59ec00940bd8db2163a00bc01701a21b3c0088e2b017e388c05e84031c4e373c2dc840b19e102f600b80d11c5602fc71185d1017a1b1c67880a118fe02e41ef8e16817b005c0688e2b017e388c1ef80bc817f098c36780110d8a02f405f8403000e31fc33e92a901c902fe00885d10d9e1b1405f86ec81cb17fc706408787be003a00bc0d1113a48844fa895512f2004400b8e53010e1b1c3628d2b1d360284659855f1d220a8419b95f31bfe1ee406a849b28e5021e44e895512920044bbd84050b9a3a4402e80372be63a7c06a867707a632cc0508d2a80bb004474d857300ba19bc201401781a2227491089f500220fec2e886c70d8a128c37780d5002e100c00380e5010e3922072c0e5003f091c00f40e580223144693855f015f00dc68c40878d8a3a5c6548475010e39f41cb845f015d005e00886ef0cee005c06f925918a1037e00880de802f004465480171a4103460688c168143004405040dfaa1e001a06bcff9187d034661084c101a230fc20180d70d8a5f942058c3c81af1b64607849b0022001c5ee86cf01ae034c25386cf002219f40c2866100e227dc5f789db048e1b0c2fc82be81af00440038bdd18620ea48878ecd0cfa3fe461e40d1898200440688bdd297629a43628c3101a70f7c61e40d18022001c90e8bef015a0306a878c3c817f27d49108b6d1c1a17fc05ec2630d9e016470b8019892a006205cc4bb00223daa056c0110cde01c2054c6c5002215ac2fd866f27f902869478006813b03ec1184095802202260cd800680cf004400b405792920d6a026c0d50359007e7fc816e802f487400340158022023408484de8023005400888d500ce0054060801f002a005c008c10700220054098402fab521f4c6a983c7005e216405f964c802f2354033802f002a098c00a88d52b52376c00b88d523ca00aa00bd691002d0046b8b8011003e005425388d5009a00ca008c8d52b520042026c7bb1b25004625388d500221eec00a8d9280230f7c00b801504c6004402685d11c923224362867d099d013647180151ca50046026805511c6004446a80ef282d013600b801504c622744aa8949002a33f4a7b8dda803f00546a74017802a00446104015802e007c00a871f0b1900862c08df2802b007c00b801111aa00542da802111ae30c42e8804d1a2212cca68946b28ea039c4248e7d0c0a061433e800f00ae369c3cf80950112396c21985f7043a39d404580ac8113113c0f783bc809b0084008801711ae30c42e8801f002a16d4363950d01ba291404e894d0206003c4948149144e39d2010c01f002e00542da849b0022235405e8089048e12cca6894751092035c36281850cfa013401080a113be5b8430c800f0bf21b6c36140a1886e26bc4c5945f0ca1008600f801711aa12cca3a80d7004216d41e185890afe021ca59966d0baa39b4715816d2d35025600f801711aa12cc07394750b6a0f0c2c4857f0baa396c22782c3110a10a2044c021003e005c00a85b50936235469586c7030254344a58989009a0b8c21b847308e2156c75f83d8809b005c00f8e84802b007c00b88d5009a1624044801511ae005c6d380111862174400f804d0b120f0c46a8d110d8e53dc5228949020627dc04a80d1001e1a6c92d81dd08fa11dc07340958022005c618801f11aa218ca3a968508fa39d492d80eb070d005600f8017009a162446a80151a560226a6894b30356542c0c782490dba045c093933c802b0084a7b8949134e02f400f8017009a162474280151cda076c265801f002e118c46a83c707ae055406b8073110e1f241c380951195013618d80170786004446a804d11ae30c42e8808909665344a3580550eaa028400f801708c62354a3a8e7d0d8a1f24073879f009e396c25f80a9117a21c43c388832a660e1cbdb8eaa815312fc00f80170cda1a6c40f81cd070d0286026801711ae369a044c04d0022005c46b8c310ba21b3c00f83c311aa344406e94f702ea251c4a6866d244224a40a2808b1b4e118c11d81bb014209a41c3847301a214942ad404d803e005c05e88d5009a0044742846328d653443aa83c30636015425987c901ce1e7c0278e6d004a003c34d8440809f1e7c23182c300e6052c21482270605013601086cf003e005c69594f7128e252491089f7009a043c05e84631d0a3a4490986a901720e92026c021003e005c69594f7128e48844a489a711aa02f444e8e851c563a6c9099475002a06ec23f969b1cd9005e0088017009a1c9c17c8d3f009e0f7c02687271bee19f436280df094e007c46a857f01121eec2ff8dc71bc617442674089809a055a027c153009b235400b94d110920f7c00f8011009a022400182f901a617fc0278d750ba235546b58433030a19f4302805702de)))) (q (q (ReplayFast.packedGroup 6 0x33c436386dd0066092400880070232100c01a8c170d9a174437689f7129201341e9401d806609240308095182e31fc1158e17086e15bc33b867d1c4e3fe4711401b8dba09240a18047120e032a00bc0110039005600a83df002a238c0158017002a129c0098033078607fc09a801b018a06cc12486dd0d8617e403489f711be233c424806b0ba23a6c02e91791a5501ae00886ef208a176c2ba4069894e031414e81ff1292276ca868d212f360afa028c01115163484253829f0059006e26384a524da51fc92a8370802b006cbf18014803700540158135002e004c0198249003601040cf401b802a00ac09a80130492067c00a802b002e19dc09a8017002600cc1e1824900221b7490e801b00aa0ea42e485db0dde27ec4fc8a0112520b944d7862f1d0a39d404882d301aa096c0bc81d90c4608748e583cf22a500560158015002e07fc0098033078606cc062806900220142034c135002e004c01980410806015e1d490128083004454586771a22184c6954015a3e60052016c185015100560158017026a004c019824900221b7490e86c30bf20054007835308ea00b47428e9b1d2212e424a843705dd00b600b8475002600cc00885d10dde27ec4fc8a0112520b944d7862f1cfa39d40c285f705ee10cc08195bd1cb5005633b80150d8a39f43098e9a802b19dc008863513ee27ec4fc8a0112f2276c48282e5135e18bc73e8e851bda061405486170ba20c2c24d88491096005456187b901b20ca440680b10fc21f8c10c81c1005900ae00b801300560104ad98013006609240088bef2fca129c545950d030230fc4a586db13ba3fe43618c3d0bf219f415f4041805608ac009402b802e004c0198249002200ac0208057014e01a431789a7129254347fc8d2680d3004c12480ea80af5f940344041802601840158013049230c406b8011002600cc00b862f135a268cadb85c9003500ae00b801300660924008802b00ae0a74034806b2a1a06044a5894913ba269c3178e7d1d0219f436d8f450b9201040f582f080d7004c1888d2680d300445f782751861015e00980610056005c0098033002230c461e8c3f09722a541a989ad23e630e44d182e1188500ae00b801300661b340538c31187a12e4362802a802f005c00982490022015c62886c700d201ac64e84b92a1e31d490c8bdd014e3fe4657406b87be01a600b805718a2004c01983c3002232a40d9818b00d2327425c8b0680d3004446f902880af004c0198011000e046402b950f092a12e420186cd00220a740178019221e5f7402e405781be004c0198057002600440038119006a092436e83dd0535015e0088119000e100c0af806a805f004461e8bef003b015c6f940178026007405094b517ba00cc00880170036007c24a85db08420344652401d802600cc008806102c6005c5ee8ca9097212548f986c5084232cc4d685d10032268c377807b06a615d200bc22b0022022464e4013802e351400980110bc2005c08c80691a9e316c07b8d3f0616126c0178d6b007e35c40028a8b0cee35d4661947d01ea01e400e8d6104b657cca6287b90d621acc2a7860f0c5a359431886e5134a172c9b89204805f00440098017023201a46a78c5b0d8a00746618a8b2a1a00bc6b8894911c6033436c823513ee35d400182e10bfe220c6b281f30fdd007600b8011002604640348d4f18b651f40cc812b1ae1005e00980170022046463f826301ee373c24d801d19e2016436381811c4e028c01f8e76803b004408c8c7f04c651f40cc8e1714d2389a00bc0e5002e004c0028011023201a4056801d0982004408c806901de1b1c0088e4f195e0a341ef8e80803b004408c8069015a03240088119019a1b6414882350206046c0b3801d073253142898574819300447278e97032a01c2056c6c70486004408c85bd191202b424e8ca901ee31d41ef8c9d01ce0324291403f83be00fc7fc40e5802e004c00280e5002204640348cfd18a21b3c1ef8d1114d210dca9b81611a4d03be7fc8291007f092c01f40e5802204640348cfd18a21304367829d2f3634842de95210056349c0818d1111c60a42015c4950055005e0098005002651f41238011023201a400b80e501d603bc0848ff91c9d0426009801101ea091c30789ad1346041e7fc80111d3e57cc1688e8c81d73fe474040e58026004408c8069002e03d407580ef020e039472741078026004407a86cf0c1e26b44d1866101ca3a5a077c01101ea04640728cae81d703d4a3e8e8101cb0d8412d4017802203d4a3e8119002e03940738c891ca602e42e595f31c85039e2608011023229a424a8cb309b257cc4d68ca5134619d419040e5802203d4a3e86cf0232327412d85bd2ebe071433b81790d5e255c91082e5120627d410b864b0dde57cc2a48e74802f004407280e71c92005c64440e7829a0044534849507de32a2072c011193a39f400bc6c50b79004e00980171a8900be034801118b6353c6b0854f0519008646d85df005d005e0108013002e00445fd8cc301ca1b1c4718d3f24363582072d7dd002d034647c94ce80b3098c0088cf1151631fa009c0132fc6005a015c0110835004e00b80210026238c02c8011053a5f74003802b04c631fc678828d1c2d00ae46d8011000e0a74bbd802b09f9004e00b802100225f74009800709ee06cc028c8db2051) (q (ReplayFast.packedGroup 6 0x28c3758181030e05f44fb8a9f00922524a90832f00160f4a004c0050022069c3678243023200746288d0719ca0ec421997f514ee12fc0e1849b0d62255c4ad847b0ace263c1848d11082213141c794448007007c36380110032001400180092a1a25244fb86eb007e00e2004c0090032007c0018011023200fc65740098032007c0088005034e1b1c08c8a8b2b7e31d405389f71402316c4a489af07a6208c64e838f01aa521400240038022001424e86c70232005c015950d0302252405189a713ee1bac01c9055063a048c237802d0c36000c004403983ce5f12015c011023232a4657807120aa316a00fc019003a00e4015801d000a007c1608d26803f004408c801d18a20014534801e8073007400280190072361c6884039803a0a740028011034e339424d932b006b0444661401f83ce330a00cc01907be006401a801f01be1b1c008950f00a2122401c936718ea0aac6f240398d8e00445ee82ab1855007e01a849d0d8e00640028011008200e400f8045009a54340c08f4511c6252405189f700ba157c2e88e91006e3a7a026c6c700222f7463a88e30b6e1744659401f803e001201cc6c70022543c0288045001e540c02681f9007101360088bdd04062fea022c0110d9a2a2c5ee94f318e9010606f8018806b00641ef801d01be31445f78d11086e15bcbf18d2a803f129c00f402b87be344200fc30f0706510cb084019803a004414e8035092a00640158013003e01344a489a705ce019c649401f803a001493f801e8057125400e829d00221b3401584b709cd006601a849509a2007414e80110032004c201800f2a06007c026894913ee1bac36797c30073316c69f843726cd007e008932b1985006601a84d1003a001400886df0c7a00bc00c801718a204740208039151d005e0088a8b002d006600e829d00221b3437589f7129200bc01a8005000e12c418787dd00320f4c06a83490702007a00cc011000e493cad484b12d1e1b3400e829d000a0064661888d03b601f400f4035803a0a740028011006a100c02888e3008a25244fb86eb0dde1b3c02f85d100063a7c06d8d7480bf001461f8bfb01b6000a022c0350806014400284c5003a01340224051803a00446888c311bda0144a79405d987e5c2c5fd4051800a49fca6d404d8806004c00e829d2a1a042c5ee4045884a335201ac01d053a004436686eb13ee252407e80510066314400bc017195100ce2538005098a004400383832a8100ae00e8d07002e398a00fc01d19aa005c6dc4019802212ec0fc80191a550076a5a803523e6011400e802b0066007c0498247000a353c72985d1096606a443592590172065c1aa805f02dd011600e802b0066487400f8093048e00140088bf3180612cc0d4886b24b2208c0cb8355134a017c91097b302dd00ce015801f003a024c1ef8e3a8057007c00e8093005648740088d4f1c92182c36281048057007c00e8093000a00446108d4f1c76394c72485d10d9e00ac02a80bb0cc238cc0198d92805b1fd4198401fa3e652d402682471ff205bc016801d086e007c33b805d009a0114002405d9aea15bc5fd404da96a017400e802d086e007c034800501260132034cd6b1aea16ec5fd404dae16013202ec02d003a10dc0ff801102de0654366805d2f5e1982033c093002211b202ece9b0ade30f200fd1f3003a007c07a805d002200b424a84372a3a26b44d18a69048e041a00fc05d002200740168a69003d0176008801d0d9e00b421b84952a3a26b44d186610ace06ec1058a69000a398c74b8887266a36e202dc98700b35ccca8b966e809b1b6c26684b3048e0d4cacf80db046a1b0c0e781ed011e21041aa86030b561d54089402da3e6013409a800500b2016c2e485d10b9a3a4497d833d02de00741ef88df005a3a6a02dc01111be0ed202cc04d026a007400280111d0a174402c8e5b0866016c0b7805d1ac2094473e867d0dde27e4172957f07d50176259857f1cfa496434785fd10c613c42d1863280b7396c00e8093002219dc0e386ef13f20b94bd585b3043239d40bc869f0509016609a805902de001492c950b01da369c27a8a8880b3004474285d1003a19dc37789fb120a001409a80970126015492c83b51b4e035402d82bd089e51bc21d404da3e652d402685c9000a30c462185cb18724bec02c833d187d016600e83df11be30f4016d4d1109200b2026d4b5009a00746188c2b0866016461f80f317f615fc0694059803a004433b81c70dde27e417285e4809b52d42ff8c30808f0e4400240458dba0a1a00ec067003a316c01ad27f000900760338045003a04d40028011005631d401a8c9d104626b44d1804702de007c05e40478966019c00e80110ad6533c654834d194900d603380050f4631b2019c9fb120a27d49108005098a1b3c0088389088e0af417f82670f1a223c106402b81fe025c3ee8ba8805312ec3668011092a00640998e6c803707c400d401da96a2f740028011000e03c404b401b82520c3c2578247099202d495b924b00520384163812f0445005634f81728027004400381190805001600a80050026006c8f9801580261b7400a803304920044715801d19e21b1c0158c7f00b254340c08e27129625247fc89dd13ee388c33e866105c21bbc35a8e1d0b92185c1b18a270d2e0bc428188132e2900ae00a8013003a) (ReplayFast.packedGroup 6 0x12641f04031894a00c2054c673015102b636b8695089e0b7c23e88fa815310dc0c28658814f07245bf40a391be0252050c8d5013f025400740038006347204bc00318b1025600182648127000c7de408f800638ba044c0031cad01f60018e6a80f7000c653407980063982039c0031cf101c60018e9880d7000c6a6406980063572033c003193501960018c8480bf000c722405d800638da02dc003192101660018cb080ab000c627405180063782027c0031a7901360018dea8093000c63440478006363a022c0031a1d01060018d28807f000c68b403b800633e201cc0031d4100de0018dfc806b000c7474033893e2092017c6d7246900b600180ce80573ccc84b803b215e0c0c3ba802d21ae00bc7eb876b005500be84b8f33005e00ae86d859d005500be00181030eea00ec76a8ed10a924bcc96c8e0526f627044e1813d097a4a7c4e88f930b4643843a292cb052e0c2c19183b1232e1ffc2e9402d8eea150c7dc95d88057425c87087450eea3ccc01d859f1f263e5c14a93e712be25944b383fd259a28bc489802b21ca00b486e95430a9a4144a9292ef22d207fc282863d1e9a3f5a016c745270240541ea889b000220e4427402b8b3e3e4c799802b0a9a229c86e402b9fe20a52006c003001900a60018d7280230074001801102de1a6c3698c40803f00440b7869b286d0076008816f0d361b4c008816f2966007434d831f00ca088423b401d800600440b7826506ba117434d86d908ee08d4047888d118a027a00dc0031b5900660fa80e90032195c2aa91ea80331584bd440178006368a008d23f000b00149f688dd000b004c008974d0009004600a800501c6000c00297611ae61b4438180030036015400b88db2992530c03288610f8a004200bc0031882125400d8dfd04ca3a8446a92251046040c4d289ab2442241413481bb1b82000c46a8451057a5a6c99a95330446223474787df1586173c6bc401580063a0a002d449000a48fc009c0031ca1002636894e0800b058c00485e90006004c00480050786350ca6494c311b601948fc87550f8a01540128e0b009e360a009c0130bd20022009c009000a003c0018d73000612541e186d129c2009446a94d128d647243aa87c500aa01947358011809e3702007c0031881002600494490017000c7144009a892000c0028d73000612543688c410006099446a94e0800b002c936947f031e571431e824711c60024002400b800618f412384b31d06518c12f94b3031e0ffc0018e8300131b542ee86c30cca5692003c0031b8100160018f511881000e00880bf000e0014088800b0006353c0018011000e046464480090cfa004c7244009801e002400180050022001c0d38ddb093e046464486c70146060c01f8e48801f002400180050022001c08c8c89071e1b1c72786772fea3b2c719400b8006004400381190012004471d8c890406353a003c00b008e001a005c01d000600140088c2119fa38ec0fc927f1a9d001e0038003001e002c009cc890d0219dc72180371c9d003e004800700061b1c0088c211ca617442db950f1bb5002e06f8006801300740018cfc800f000c6108e530ba2007414e8cfd1c9200440038c890cfa1bbc2db89f71bb6276c201924f10920402003c01d053a000c67e8e490022001c009866f2b7e17ec4fb894913b6493c3ee88490c2a140c00487271c750026bd080d50b55000e00488df000a129c3dd800300160f7c00785ff119e2124636950d0cfa252c4c483c11b2d003e0028009094e237c3dd83df0016000c00e8c470cfa3332005c0330013000c008800b0232002400a800f0032543433e86811292005c4d3861a803300543638011193a324c65782e7134e2524bec8df302f24d7c6544015803a00446838d112f3631441d882e70862125433b8681134e349c02d8d188013004400486c7001e005433e86812c32005e73e8e75006e3a0200ac005002200240078119193a32bc82a8c5b09762c1c0c5803f1951003e00881190cee029c33a814d193a316c652886309760482005c003000a004400a801f00162a2ca86867d0d02003c4a48019134e019c93f8d608017000c00a801f0d8e00440058013080632745ee84890051002e0018015003e1b1c008866f0016005c64e8bdd029a1224a878029a6ce31d200bc0030cde0014008800724fe005a005c6c7000a0044005800701f2543c00e802f005239f200fc01d0022341c68883b1092a0b9c21889a7130e007cbcd8c510cee1a0469380591a31007e00e8011000e004c337950f1a4100560018011001200540ff8a8b0cfa1a040079503003215e401b8d6a8033004410180b6802b005400c8013195e540c62d4019802a000c002866f003249fc62d4019800a00440039637002f543c6b5401580060024008800b000e004c337801503f2030200ad50f1cf9002e0088c9d03f22f72004c01d00125e6c62886770d0202bc6934009803a00440038013096219bc33a8d211a32114443184f10fb61f2c03981150029000e004800300220064002800b0d8e005ca86894b129226244d389f70dd61b2c00f84d307820b9c0dd88490056129c1c7897111a65f143ec8ecd081900aeacf8d60803f04446aa4017803200240088119000a316c05384f3195d002e00e80350009002600180190d9e004408c8135000a0d3c00486c7093a))) (q (ReplayFast.packedGroup 6 0x26a44c382e5002600940e382d703f6085410c887310ea19cc47e806700e21eac013850f2111009e39d92fd2d510096006807c8047007c00c81ff005a028c0068047026a027c0018253014206ecac48aaf261e05acb79801508ce26a417280b900cd007e01681ff0366031402080a3026a027c00182530142005c006808f2a1e4de400f80690196013a00fc0c5008229a40e2804d01ba3e1a001c02307fa00b431e81ff026a027c36c8025015a221c00080a3004e06cc00f88af114a113c80f90250eca20e443d8a3b12ea404c0ff81b31d760ff403d83ad069e1324258830f2496105420b9011000601bc15d401f805a031405681ff0366007a013c5fd10c61a3c2d6402588161b64016858e80471b6401681ff002e102c2c7401783fe010404680c4801b005c1ef80550019003e04c8012801b00340078017013e218c05d8273010e132cb7e86dd014a49fc479922903ca026c0118025089e22c444c808900f6432400080ad21a2032441c80a70a2a57a2012d0c12a1e0ea2011c00d01760054010c02100b1005e265800d2dfa005c00c80a90baa52cc92c950b04e2102401e96c6804310dc0094017adfa17fc02a8039001a027ca8180bb04a600ec0d98017203a008492787dd11422234810901f00021fec40286412046406c2d7901880435bf42ff8055001a02ec0d9803b00ad005e05d809f07fa1aac4588897115a228c01390150002407c81280170eca1cec80983a92d520d3c15e8a09056a404200fd015086e005200ecd6b1be601aa00dc07300be009403c40038366000c8054019803e006403180ba8033018400c85db00324874115801f001e0074061801b1e62177c1d64019805e487400f801d04560064061800f0036030200cc01f003a008411584650996008c0259425264a006412d84db01f611fc0968245016a1af444f8177085a01fc1aa4019803e0074010822b08ca132c011804b284a003c00c82711efe03ec98740198032144c1184019803e0074010822b08ca132c011804b003222c48f2809e8047007c007804304b602cc03a93b080434874115801f003a008c01083ac805f007c0244023802e430200ec25d003a003a00fc0b7003e02dc90e86d7048e01dc017925504be136c0768171090a00c406393a1004600d498082cf01a600fc02d86c31f6e1a4c30392c12f6900fe0299487010200fa029c085007d00d690e80b70062008c9d080c7005e136c92a825f01da05c403b82470bde167c01a86f9296100d624286d70dfe014ca438081006a22bc450842a80a71b5c37f86c300da02143038035115e0342018d21d045602dc01784db24aa097c07681af0746014c03b86d7048e119404e85ef0b3e08bc3618355036a17f4311816f0dfe00c4a438085015e02c40648090806323540408030813b4c0401784db24aa02741189486813b1a74987402f84ee027436b847d11e612ac12d816b005e4a32025c8af0f4a027a021c04300963ebc13840c1af763cc2059c27104b6292c7bf402fa562189c017403f915a00fa03bc0b300ee292cb62825a81671b5ca4388f300ea11f4b644049801e007402440ad815a0102018c0311e760ae405990fc8063033c01880c121d502c68d891b3016246d2057c0d5238102b60c080c480cf0324032821a808f011c02e8066811b02341ef8863002a024c05780dd249e00da046c059001a003c04a88df007606cc02e9015115e407c458901d08ca404c17a8f19015a0034007809511be017480a889908ca22bc4528001203e493c81287650e76404cb5482f505ba0ea45048f1920220d3c917808d056d035e0bc803280b304e402c40d59ea602cc8de40898272012202ec047011210cc02e40d3a60222c416740d18776216c21540cf9e6e02c479a40cd9e66437410490508063156401840c98cf200c2060c54d006102ce2a18030816314fc01840ad8ac600c2011c023021900161e18004803b04d400e40a98d1602f2048c66318c1023e2809326808f023c023407b816e0eaa032c0910061006600c85990061016e7db95b0802f005c024404780b610c4032403f8b2602c40184035888600c601a85dd006a1bf401a807b007e535c03d803f008e32947468e870ce600d40b4868b1aca390c36880a9255239d40188e5e80f7011c6528e8d006a1a2c46e8e43093a01ec74386730d925b943268141129625244248e5f05ca269c7569439119e39d46f8847f086e18fc32181bb1c3a5a6c6d8407b837200d2023c0350d4e4b0c2ee8034802f005c21b804680ab17a4010403b80060154032818b00f5000e00180c1007500fe01f868b11ba33cc0dc80c9197a1b5c05982130dfe342462681b3086e081c0568cca819300fc0dc88dd27da313401f82a51a2a1a2c6798d13019202a468440c9807e1a2c0d98c4d054a17fc09280c8819703745414045808a017424c803a808b125424e80448133002c04c80368043238c05f81350041028600680a08133090424a8098814f3cc405390128133037404c40c983ee051c650900a818b00b4009402b80564362047c435086e023a00dc01b01220122060c18300bd015e93f8056817f003400740bd801a02ee016800e81731eac2878a5c816302c426b8a55232902de346800c816b1a1405a8201041e415a05acf3b040a3ca2058c4d70162155429e8f6681633d7c2a491e0815f) (q (ReplayFast.packedGroup 4 0x493c11b80d7006d002626880950976028424a84d9134e252409a8253000a01046f989a52442579c0dd800910e21914323801908a20564214800b00e20ac415e86a32a1e0d341d6813e8033134425d80a1092a13644d38949026a00140208df3134a48845b680bd00361a8c431950f2192446c02883ad0066118c1e890dc802f005c0018058802f001c25d80a1092a13644d38949026a00440208df306ce01c2003c0bd0025000e04a80a1026a000c0038253003229a4062400781460054003801d001a52cc0168016803b028401680a3003e119c4d482e5134e25240038135013e000c12994b3008202b400e82a70045007e0ff805d086e00340354007800e00b40ff80210033028c00a40078146028400382e51352119c00a4007803205e409a809f0006094c003801f0429001e09a809f0006094c0bc80230032009c0038219003f071401440078116082409a809f0006094c339866d03fe006400f802d09664964a858025261e05ac98a84f10156020cacb802f0056001a017c44f000d00960668899115e22940124027826a027c001825302f2008c0ff8019012e07dc8288219113222bc4528673004b000482c905d0eca20e4013402380ca032410e4019804607fc01680a3001a011c00f801902f204d404f800304a6028400a8467134e) (ReplayFast.packedGroup 2 0x600141668000800b1b5400040038bba000605f8055014600540018059026a000405e80110082134402280a1001a024c26c89a71292004c6f980712a1e49fc00740018052000c003801700b2025409a8253000a010425d80a1092a13644d292212bce06ec4d389490012000444688971132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40164 : (runProg 6 (evenMask 217) (s40164,get4 s40164 0) p40164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h63 h80 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2845,(R Z7095 u24 24),(R u1 Z3 1)⟩,⟨Z567,Z3764,Z7795,Z567⟩,⟨Z1363,(R (R (R Z4798 u20 20) u63 63) u127 127),Z1363,Z1363⟩,⟨(R u109 Z2116 109),Z5509,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨(R u65 Z127 65),(R u124 Z3029 124),(R Z7337 u24 24),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4067,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1486 93),Z4981,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2260,(R (R Z5742 u63 63) u127 127),Z2260,Z2260⟩⟩,⟨⟨Z294,Z3328,(R (R Z7456 u16 16) u80 80),Z294⟩,⟨Z1038,(R Z4254 u20 20),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6398,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z471,Z3538,Z7532,Z471⟩,⟨Z1228,Z4538,Z1228,Z1228⟩,⟨Z1858,(R Z5334 u20 20),Z1858,Z1858⟩,⟨(R u113 Z2613 113),Z6887,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2879,(R (R Z7197 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z594,Z3821,Z594,Z594⟩,⟨Z1406,(R (R Z4837 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2164,Z5567,Z2164,Z2164⟩⟩,⟨⟨Z174,(R u124 Z3089 124),(R (R Z7405 u16 16) u80 80),Z174⟩,⟨Z924,(R (R Z4118 u63 63) u127 127),Z924,Z924⟩,⟨(R u93 Z1527 93),Z5015,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2283,(R (R Z5865 u63 63) u127 127),Z2283,Z2283⟩⟩,⟨⟨(R u103 Z335 103),Z3384,(R (R Z7474 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1112,Z4314,Z1112,Z1112⟩,⟨(R Z1787 u39 39),(R (R Z5177 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2510 113),Z6755,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z499,Z3595,(R Z7567 u24 24),Z499⟩,⟨Z1246,Z4652,Z1246,Z1246⟩,⟨(R u102 Z1966 102),(R Z5366 u20 20),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z2668 124),(R (R Z6944 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2928 113),Z7256,(R u1 Z41 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z3868,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,(R (R Z4897 u63 63) u127 127),Z1441,Z1441⟩,⟨Z2197,Z5613,Z2197,Z2197⟩⟩,⟨⟨Z191,(R u45 (R u29 Z3124 29) 45),(R (R (R Z7423 u16 16) u24 24) u80 80),Z191⟩,⟨Z970,Z4164,Z970,Z970⟩,⟨(R u29 Z1567 29),Z5067,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2324 109),Z6230,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3434,Z7492,(R (R Z377 u16 16) u24 24)⟩,⟨Z1137,Z4406,Z1137,Z1137⟩,⟨Z1821,Z5224,Z1821,Z1821⟩,⟨(R u49 Z2527 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z516,Z3644,(R Z7653 u24 24),Z516⟩,⟨Z1304,(R (R Z4705 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R (R Z5411 u20 20) u63 63) u127 127),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R (R Z2759 u38 38) u62 62),Z7008,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 (R u124 Z2983 124) 126),(R (R Z7306 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z722 u110 110),Z4024,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u124 Z1458 124),(R Z4941 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2235,Z5688,Z2235,Z2235⟩⟩,⟨⟨(R Z269 u38 38),(R u126 Z3304 126),(R (R Z7439 u16 16) u80 80),(R Z269 u38 38)⟩,⟨Z1022,Z4206,Z1022,Z1022⟩,⟨Z1641,Z5097,Z1641,Z1641⟩,⟨Z2447,(R (R Z6318 u16 16) u80 80),Z2447,Z2447⟩⟩,⟨⟨(R Z405 u80 80),Z3489,Z7513,(R Z405 u80 80)⟩,⟨Z1178,Z4470,Z1178,Z1178⟩,⟨Z1837,(R (R Z5267 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2575,Z6847,Z2575,Z2575⟩⟩,⟨⟨Z547,Z3716,Z7735,Z547⟩,⟨Z1344,Z4753,Z1344,Z1344⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5449,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2791,(R (R Z7076 u16 16) u80 80),Z2791,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2857,Z7144,(R u1 Z8 1)⟩,⟨Z574,Z3793,Z7816,Z574⟩,⟨Z1370,Z4803,Z1370,Z1370⟩,⟨Z2136,Z5521,Z2136,Z2136⟩⟩,⟨⟨Z139,Z3045,Z7356,Z139⟩,⟨(R u113 (R u65 Z876 65) 113),Z4080,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z4990 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2268 u60 60),Z5774,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z306,Z3339,(R (R Z7460 u16 16) u80 80),Z306⟩,⟨Z1042,(R Z4266 u20 20),Z1042,Z1042⟩,⟨(R Z1735 u38 38),Z5138,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2492 49),Z6534,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z477,Z3566,Z7537,Z477⟩,⟨Z1232,(R (R Z4552 u63 63) u127 127),Z1232,Z1232⟩,⟨Z1862,(R Z5341 u20 20),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z6918,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2884,(R (R Z7201 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z601,Z3830,Z601,Z601⟩,⟨Z1410,Z4845,Z1410,Z1410⟩,⟨Z2172,(R (R Z5580 u63 63) u127 127),Z2172,Z2172⟩⟩,⟨⟨Z178,(R u124 Z3093 124),(R (R Z7409 u16 16) u80 80),Z178⟩,⟨Z931,Z4123,Z931,Z931⟩,⟨(R u93 Z1531 93),(R (R Z5041 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2288 124),Z5994,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u103 Z342 103),Z3395,(R (R Z7479 u16 16) u80 80),(R u103 Z342 103)⟩,⟨(R Z1117 u24 24),Z4326,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1796 103),(R (R Z5186 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z503,Z3616,Z7596,Z503⟩,⟨Z1251,Z4660,Z1251,Z1251⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R Z5375 u20 20),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2673,Z6949,Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2946,Z7291,(R u1 Z45 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z3923,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1445,Z4906,Z1445,Z1445⟩,⟨Z2210,(R (R Z5637 u63 63) u127 127),Z2210,Z2210⟩⟩,⟨⟨(R u1 Z195 1),(R u126 Z3202 126),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u1 Z195 1)⟩,⟨Z980,Z4170,Z980,Z980⟩,⟨(R u93 Z1590 93),(R Z5077 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z382,Z3452,Z7498,Z382⟩,⟨Z1145,Z4422,Z1145,Z1145⟩,⟨Z1825,Z5240,Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z6805,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z524,Z3651,(R Z7667 u24 24),Z524⟩,⟨Z1315,(R (R Z4718 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2030,Z5420,Z2030,Z2030⟩,⟨(R u126 (R u102 Z2768 102) 126),(R Z7041 u24 24),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z2988 124),Z7310,(R u1 Z99 1)⟩,⟨(R Z747 u16 16),Z4036,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1469 29),(R Z4947 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,(R (R Z5697 u63 63) u127 127),Z2239,Z2239⟩⟩,⟨⟨(R u102 Z277 102),(R u124 Z3308 124),(R (R Z7443 u16 16) u80 80),(R u102 Z277 102)⟩,⟨Z1026,Z4213,Z1026,Z1026⟩,⟨Z1654,Z5104,Z1654,Z1654⟩,⟨(R Z2457 u16 16),(R (R Z6333 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z429,Z3496,Z7518,Z429⟩,⟨Z1182,Z4488,Z1182,Z1182⟩,⟨Z1846,Z5294,Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z6853,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z554,Z3729,Z7747,Z554⟩,⟨Z1349,Z4758,Z1349,Z1349⟩,⟨(R u103 Z2064 103),Z5458,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2816 103),(R (R Z7081 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2866 u24 24),(R (R Z7189 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z581,Z3799,Z581,Z581⟩,⟨Z1381,Z4815,Z1381,Z1381⟩,⟨Z2152,Z5535,Z2152,Z2152⟩⟩,⟨⟨Z159,(R u124 Z3081 124),Z7382,Z159⟩,⟨(R Z904 u20 20),Z4095,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4997,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2272,(R (R Z5785 u63 63) u127 127),Z2272,Z2272⟩⟩,⟨⟨(R Z323 u39 39),Z3355,(R (R Z7464 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R u93 Z1076 93),(R Z4275 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1750 102),(R (R Z5147 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2497 49),Z6650,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z488,Z3581,Z7548,Z488⟩,⟨Z1236,Z4567,Z1236,Z1236⟩,⟨Z1866,(R Z5348 u20 20),Z1866,Z1866⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R (R Z6934 u16 16) u24 24) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2890,Z7205,(R u65 Z32 65)⟩,⟨Z611,Z3848,Z611,Z611⟩,⟨Z1414,(R (R Z4858 u63 63) u127 127),Z1414,Z1414⟩,⟨Z2182,Z5594,Z2182,Z2182⟩⟩,⟨⟨Z183,(R u124 Z3097 124),(R (R Z7413 u16 16) u80 80),Z183⟩,⟨Z936,Z4138,Z936,Z936⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5050 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2300 45),Z6046,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u103 Z346 103),Z3413,(R (R Z7484 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1122,(R (R Z4367 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1800,(R Z5202 u20 20),Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z507,Z3620,(R Z7633 u24 24),Z507⟩,⟨(R u29 Z1255 29),(R (R Z4672 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),(R (R (R Z5381 u20 20) u63 63) u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2708 113),Z6954,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2969 u60 60) u62 62),(R (R Z7296 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z692 u16 16),Z3983,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 Z1449 124),(R (R Z4920 u63 63) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2219,(R (R Z5646 u63 63) u127 127),Z2219,Z2219⟩⟩,⟨⟨(R u65 Z232 65),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z232 65)⟩,⟨Z986,(R (R Z4187 u63 63) u127 127),Z986,Z986⟩,⟨Z1606,(R Z5083 u20 20),Z1606,Z1606⟩,⟨(R u45 Z2395 45),(R (R Z6305 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z391,Z3458,(R Z7503 u24 24),Z391⟩,⟨Z1160,Z4442,Z1160,Z1160⟩,⟨Z1829,Z5248,Z1829,Z1829⟩,⟨(R u113 Z2551 113),(R Z6820 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z536,Z3668,(R Z7687 u24 24),Z536⟩,⟨Z1323,(R Z4735 u20 20),Z1323,Z1323⟩,⟨Z2050,Z5431,Z2050,Z2050⟩,⟨Z2773,(R (R Z7068 u16 16) u80 80),Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2999,Z7315,(R u1 Z103 1)⟩,⟨(R Z771 u80 80),Z4050,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1473 29),Z4956,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z5711,Z2244,Z2244⟩⟩,⟨⟨Z285,Z3319,(R (R Z7447 u16 16) u80 80),Z285⟩,⟨Z1030,Z4227,Z1030,Z1030⟩,⟨(R Z1658 u80 80),(R (R Z5114 u63 63) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2461 u16 16),(R (R Z6341 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u65 Z446 65),Z3503,Z7522,(R u65 Z446 65)⟩,⟨Z1190,(R (R Z4510 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1850,(R (R Z5302 u63 63) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2589 49),Z6857,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z558,Z3741,Z7767,Z558⟩,⟨Z1354,Z4769,Z1354,Z1354⟩,⟨(R u102 Z2068 102),(R (R Z5472 u63 63) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u103 Z2823 103),Z7085,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2872,(R (R Z7193 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z588 u16 16),Z3813,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1391,Z4827,Z1391,Z1391⟩,⟨Z2159,Z5544,Z2159,Z2159⟩⟩,⟨⟨(R Z165 u20 20),(R u124 Z3085 124),(R (R Z7401 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z908,Z4104,Z908,Z908⟩,⟨(R u29 Z1503 29),Z5006,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2277,(R (R Z5846 u63 63) u127 127),Z2277,Z2277⟩⟩,⟨⟨Z329,Z3373,(R (R Z7468 u16 16) u80 80),Z329⟩,⟨Z1091,(R Z4298 u20 20),Z1091,Z1091⟩,⟨(R u102 Z1756 102),(R (R Z5156 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2505 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z495,Z3589,Z7555,Z495⟩,⟨Z1240,(R (R Z4587 u63 63) u127 127),Z1240,Z1240⟩,⟨Z1870,(R Z5357 u20 20),Z1870,Z1870⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6939 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 Z2895 49),Z7212,(R u1 Z37 1)⟩,⟨Z615,Z3855,Z615,Z615⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4867 u63 63) u127 127),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2187 u110 110),Z5604,(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨Z187,(R u124 Z3101 124),(R (R Z7417 u16 16) u80 80),Z187⟩,⟨(R Z960 u20 20),Z4150,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1555 29),Z5060,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2305 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z357,Z3424,(R (R Z7488 u16 16) u80 80),Z357⟩,⟨Z1133,Z4382,Z1133,Z1133⟩,⟨Z1815,Z5211,Z1815,Z1815⟩,⟨(R u49 Z2523 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z511,Z3637,(R Z7641 u24 24),Z511⟩,⟨(R u93 Z1286 93),Z4680,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2020 103),(R (R (R Z5402 u20 20) u63 63) u127 127),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2734,Z6958,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 (R u124 Z2973 124) 126),(R (R Z7301 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z714,Z4007,Z714,Z714⟩,⟨(R u124 Z1454 124),Z4932,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2225,Z5659,Z2225,Z2225⟩⟩,⟨⟨Z250,(R (R (R Z3285 u60 60) u62 62) u63 63),(R (R Z7435 u16 16) u80 80),Z250⟩,⟨Z1018,Z4194,Z1018,Z1018⟩,⟨(R (R Z1630 u16 16) u24 24),Z5089,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3464,(R Z7509 u24 24),(R Z401 u80 80)⟩,⟨(R Z1170 u24 24),Z4455,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1833,Z5261,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z543,Z3694,Z7717,Z543⟩,⟨Z1330,Z4745,Z1330,Z1330⟩,⟨(R Z2055 u39 39),Z5439,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7072 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3021 u60 60) u63 63),Z7319,(R u65 Z117 65)⟩,⟨Z776,Z4055,Z776,Z776⟩,⟨(R u29 Z1477 29),Z4969,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2251,Z5733,Z2251,Z2251⟩⟩,⟨⟨Z290,Z3324,(R (R Z7452 u16 16) u80 80),Z290⟩,⟨Z1034,Z4239,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5122,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,(R (R Z6346 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z459,Z3528,Z7527,Z459⟩,⟨Z1197,Z4527,Z1197,Z1197⟩,⟨Z1854,(R Z5322 u20 20),Z1854,Z1854⟩,⟨(R u113 Z2603 113),Z6873,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z562,Z3760,Z7776,Z562⟩,⟨Z1358,Z4777,Z1358,Z1358⟩,⟨Z2083,(R (R Z5498 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2840,Z7091,Z2840,Z2840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2846,(R Z7107 u24 24),(R u1 Z4 1)⟩,⟨Z568,Z3765,Z7797,Z568⟩,⟨Z1365,Z4800,Z1365,Z1365⟩,⟨(R u109 Z2121 109),Z5514,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u65 Z128 65),(R u124 Z3033 124),(R Z7340 u24 24),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4070,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1487 93),Z4984,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2263 u60 60),(R (R Z5746 u63 63) u127 127),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z300,Z3333,(R (R Z7457 u16 16) u80 80),Z300⟩,⟨Z1039,(R Z4258 u20 20),Z1039,Z1039⟩,⟨Z1712,Z5132,Z1712,Z1712⟩,⟨(R (R Z2487 u80 80) u110 110),Z6446,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z472,Z3540,Z7533,Z472⟩,⟨Z1229,Z4539,Z1229,Z1229⟩,⟨Z1859,(R Z5335 u20 20),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2881,(R (R Z7198 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z595,Z3823,Z595,Z595⟩,⟨Z1407,Z4838,Z1407,Z1407⟩,⟨Z2166,(R (R Z5571 u63 63) u127 127),Z2166,Z2166⟩⟩,⟨⟨Z175,(R u124 Z3090 124),(R (R Z7406 u16 16) u80 80),Z175⟩,⟨Z926,(R (R Z4119 u63 63) u127 127),Z926,Z926⟩,⟨(R u93 Z1528 93),Z5016,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2284 124),(R (R Z5895 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u103 Z336 103),Z3385,(R (R Z7475 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1113,Z4317,Z1113,Z1113⟩,⟨(R Z1788 u39 39),Z5178,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),Z6758,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z500,Z3613,(R Z7571 u24 24),Z500⟩,⟨Z1248,Z4654,Z1248,Z1248⟩,⟨(R u102 Z1969 102),(R Z5368 u20 20),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z2669 124),(R (R Z6945 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 Z2933 113),Z7264,(R u1 Z42 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z3875,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,(R (R Z4900 u63 63) u127 127),Z1442,Z1442⟩,⟨Z2198,(R (R Z5616 u63 63) u127 127),Z2198,Z2198⟩⟩,⟨⟨Z192,(R u45 (R u29 Z3125 29) 45),(R (R (R Z7424 u16 16) u24 24) u80 80),Z192⟩,⟨Z971,Z4166,Z971,Z971⟩,⟨(R u93 Z1580 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6238,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3437,Z7494,(R (R Z378 u16 16) u24 24)⟩,⟨Z1140,(R (R Z4418 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1822,Z5230,Z1822,Z1822⟩,⟨(R u49 Z2528 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z518,Z3645,(R Z7659 u24 24),Z518⟩,⟨Z1307,(R (R Z4706 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R (R Z5414 u20 20) u63 63) u127 127),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R (R Z2760 u38 38) u62 62),Z7021,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 (R u124 Z2984 124) 126),Z7307,(R u1 Z90 1)⟩,⟨Z724,Z4028,Z724,Z724⟩,⟨(R u124 Z1459 124),(R Z4942 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2236,(R (R Z5692 u63 63) u127 127),Z2236,Z2236⟩⟩,⟨⟨(R Z270 u38 38),(R u126 Z3305 126),(R (R Z7440 u16 16) u80 80),(R Z270 u38 38)⟩,⟨Z1023,Z4207,Z1023,Z1023⟩,⟨Z1643,Z5098,Z1643,Z1643⟩,⟨Z2449,(R (R Z6322 u16 16) u80 80),Z2449,Z2449⟩⟩,⟨⟨Z406,Z3491,Z7515,Z406⟩,⟨Z1179,Z4471,Z1179,Z1179⟩,⟨Z1838,Z5271,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z6848,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z548,Z3719,Z7740,Z548⟩,⟨Z1345,Z4754,Z1345,Z1345⟩,⟨(R u103 Z2061 103),Z5450,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2794,(R (R Z7077 u16 16) u80 80),Z2794,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z2862 u24 24),(R (R Z7173 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z575,Z3794,Z7822,Z575⟩,⟨Z1374,Z4806,Z1374,Z1374⟩,⟨Z2148,Z5527,Z2148,Z2148⟩⟩,⟨⟨Z141,(R Z3051 u127 127),Z7361,Z141⟩,⟨Z883,Z4082,Z883,Z883⟩,⟨(R u93 Z1493 93),Z4991,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2269,Z5775,Z2269,Z2269⟩⟩,⟨⟨Z308,Z3351,(R (R Z7461 u16 16) u80 80),Z308⟩,⟨(R u29 Z1044 29),(R Z4267 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,Z5141,Z1736,Z1736⟩,⟨(R u49 Z2493 49),Z6542,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z478,Z3570,Z7538,Z478⟩,⟨Z1233,Z4562,Z1233,Z1233⟩,⟨Z1863,(R Z5342 u20 20),Z1863,Z1863⟩,⟨Z2626,Z6931,Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2885,Z7202,(R u65 Z29 65)⟩,⟨Z605,Z3842,Z605,Z605⟩,⟨Z1411,(R (R Z4848 u63 63) u127 127),Z1411,Z1411⟩,⟨Z2176,(R (R Z5583 u63 63) u127 127),Z2176,Z2176⟩⟩,⟨⟨Z180,(R u124 Z3094 124),(R (R Z7410 u16 16) u80 80),Z180⟩,⟨Z932,Z4124,Z932,Z932⟩,⟨(R u93 Z1532 93),Z5042,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2290,Z6002,Z2290,Z2290⟩⟩,⟨⟨Z343,Z3399,(R (R Z7481 u16 16) u80 80),Z343⟩,⟨(R Z1118 u24 24),Z4354,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1797 103),(R (R Z5189 u63 63) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2515 113),Z6778,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z504,Z3617,Z7604,Z504⟩,⟨Z1252,(R (R Z4669 u63 63) u127 127),Z1252,Z1252⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z5376 u20 20),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u124 Z2674 124),Z6950,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2956,(R (R Z7293 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3959,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1446 124),Z4909,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2211,Z5638,Z2211,Z2211⟩⟩,⟨⟨(R u1 Z200 1),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u1 Z200 1)⟩,⟨Z983,Z4174,Z983,Z983⟩,⟨(R u93 Z1591 93),(R Z5078 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z385,Z3454,Z7499,Z385⟩,⟨Z1146,Z4423,Z1146,Z1146⟩,⟨Z1826,Z5241,Z1826,Z1826⟩,⟨(R u49 Z2532 49),Z6809,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z525,Z3654,(R Z7670 u24 24),Z525⟩,⟨Z1316,(R (R Z4719 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2047,Z5421,Z2047,Z2047⟩,⟨(R u126 Z2769 126),(R (R Z7053 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z2989 126),Z7311,(R u1 Z100 1)⟩,⟨(R Z748 u16 16),(R (R Z4046 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1470 29),(R Z4948 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,(R (R Z5701 u63 63) u127 127),Z2240,Z2240⟩⟩,⟨⟨Z281,(R u124 Z3309 124),(R (R Z7444 u16 16) u80 80),Z281⟩,⟨Z1027,Z4214,Z1027,Z1027⟩,⟨(R Z1655 u80 80),Z5105,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2458 u16 16),(R (R Z6335 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u65 Z434 65),Z3498,Z7519,(R u65 Z434 65)⟩,⟨Z1183,Z4494,Z1183,Z1183⟩,⟨Z1847,(R (R Z5297 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2586 49),Z6854,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z555,Z3733,Z7748,Z555⟩,⟨Z1350,Z4761,Z1350,Z1350⟩,⟨(R u103 Z2065 103),Z5459,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2817,Z7082,Z2817,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2867,(R (R (R Z7190 u16 16) u24 24) u80 80),(R u1 Z16 1)⟩,⟨Z585,Z3800,Z585,Z585⟩,⟨Z1383,Z4819,Z1383,Z1383⟩,⟨Z2156,Z5536,Z2156,Z2156⟩⟩,⟨⟨(R Z162 u20 20),(R u124 Z3082 124),(R (R Z7398 u16 16) u80 80),(R Z162 u20 20)⟩,⟨(R Z905 u20 20),Z4096,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1500,(R (R Z5001 u63 63) u127 127),Z1500,Z1500⟩,⟨Z2273,Z5838,Z2273,Z2273⟩⟩,⟨⟨(R Z324 u39 39),Z3357,(R (R Z7465 u16 16) u80 80),(R Z324 u39 39)⟩,⟨(R u93 Z1077 93),(R Z4276 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1751 102),Z5150,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2498 49),Z6706,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z489,Z3582,Z7550,Z489⟩,⟨Z1237,Z4568,Z1237,Z1237⟩,⟨Z1867,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1867,Z1867⟩,⟨(R Z2651 u20 20),(R (R Z6935 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2891,Z7206,(R u65 Z34 65)⟩,⟨(R Z612 u80 80),Z3849,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1416,Z4861,Z1416,Z1416⟩,⟨(R Z2183 u110 110),(R (R Z5597 u63 63) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩⟩,⟨⟨Z184,(R u124 Z3098 124),(R (R Z7414 u16 16) u80 80),Z184⟩,⟨(R Z957 u20 20),Z4142,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5053 u63 63) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2301 45),(R Z6055 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z347,Z3415,(R (R Z7485 u16 16) u80 80),Z347⟩,⟨Z1125,(R (R Z4368 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u103 Z1808 103),(R Z5204 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z508,Z3632,(R Z7634 u24 24),Z508⟩,⟨(R u29 Z1260 29),Z4676,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2011 103),(R Z5397 u20 20),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u113 Z2714 113),Z6955,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z2970 u60 60),(R (R Z7298 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z693 u16 16),Z3998,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1451,Z4922,Z1451,Z1451⟩,⟨Z2220,(R (R Z5649 u63 63) u127 127),Z2220,Z2220⟩⟩,⟨⟨(R Z244 u101 101),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z244 u101 101)⟩,⟨Z988,(R (R Z4188 u63 63) u127 127),Z988,Z988⟩,⟨Z1613,(R Z5084 u20 20),Z1613,Z1613⟩,⟨(R u109 Z2409 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z392,Z3460,(R Z7505 u24 24),Z392⟩,⟨Z1166,Z4446,Z1166,Z1166⟩,⟨Z1830,Z5253,Z1830,Z1830⟩,⟨(R u113 Z2552 113),(R Z6822 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z539,Z3689,Z7696,Z539⟩,⟨Z1325,Z4738,Z1325,Z1325⟩,⟨(R (R Z2051 u38 38) u39 39),Z5432,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u126 (R u102 Z2774 102) 126),(R (R Z7069 u16 16) u80 80),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3015,Z7316,(R u1 Z104 1)⟩,⟨(R Z772 u80 80),Z4051,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1474 29),Z4961,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2246,Z5713,Z2246,Z2246⟩⟩,⟨⟨(R u102 Z286 102),Z3320,(R (R Z7449 u16 16) u80 80),(R u102 Z286 102)⟩,⟨Z1031,Z4230,Z1031,Z1031⟩,⟨Z1659,Z5117,Z1659,Z1659⟩,⟨Z2466,(R (R Z6342 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z447 65),Z3505,Z7524,(R u65 Z447 65)⟩,⟨Z1193,(R (R Z4511 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1851,(R (R Z5306 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6862,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z559,Z3756,Z7769,Z559⟩,⟨Z1355,Z4771,Z1355,Z1355⟩,⟨(R u102 Z2069 102),Z5489,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u103 Z2829 103),Z7086,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2873,(R (R Z7194 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z590 u16 16),Z3814,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1394,Z4828,Z1394,Z1394⟩,⟨Z2160,Z5545,Z2160,Z2160⟩⟩,⟨⟨(R Z166 u20 20),(R u124 Z3086 124),(R (R Z7402 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z920,Z4106,Z920,Z920⟩,⟨(R u29 Z1505 29),Z5007,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u124 Z2278 124),(R (R Z5849 u63 63) u127 127),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3375,(R (R Z7471 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1095,(R (R (R Z4310 u20 20) u63 63) u127 127),Z1095,Z1095⟩,⟨Z1762,Z5172,Z1762,Z1762⟩,⟨(R u113 Z2506 113),Z6750,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z3591,Z7558,Z496⟩,⟨Z1241,(R (R Z4588 u63 63) u127 127),Z1241,Z1241⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5358 u20 20),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u124 Z2659 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u49 Z2902 49),Z7213,(R u1 Z38 1)⟩,⟨(R Z616 u80 80),Z3857,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4885,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2188 u110 110),(R (R Z5607 u63 63) u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩⟩,⟨⟨Z188,(R u124 Z3102 124),(R (R Z7419 u16 16) u80 80),Z188⟩,⟨Z962,Z4151,Z962,Z962⟩,⟨(R u29 Z1556 29),Z5062,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2312 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z360,Z3427,(R Z7489 u24 24),Z360⟩,⟨Z1134,Z4395,Z1134,Z1134⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z512,Z3639,(R Z7642 u24 24),Z512⟩,⟨(R u93 Z1287 93),(R (R Z4690 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),(R Z5403 u20 20),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2755 u38 38) u62 62),Z6970,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z2976 124),(R (R Z7303 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4010,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u124 Z1455 124),(R (R Z4936 u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2229,(R (R Z5662 u63 63) u127 127),Z2229,Z2229⟩⟩,⟨⟨Z255,(R u126 (R u124 Z3301 124) 126),(R (R Z7436 u16 16) u80 80),Z255⟩,⟨Z1019,Z4198,Z1019,Z1019⟩,⟨(R (R Z1631 u16 16) u24 24),Z5090,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R (R Z6311 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z402,Z3465,(R Z7510 u24 24),Z402⟩,⟨(R Z1172 u24 24),(R (R Z4466 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1834,Z5262,Z1834,Z1834⟩,⟨(R u113 Z2556 113),Z6840,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z544,Z3708,Z7730,Z544⟩,⟨Z1335,Z4747,Z1335,Z1335⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z5442 u63 63) u127 127),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u126 Z2778 126),(R (R Z7073 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3023 u60 60),(R Z7320 u24 24),(R u65 Z118 65)⟩,⟨Z830,(R Z4058 u20 20),Z830,Z830⟩,⟨(R u29 Z1483 29),Z4972,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2253,Z5734,Z2253,Z2253⟩⟩,⟨⟨(R u102 Z291 102),Z3325,(R (R Z7453 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1035,(R (R Z4250 u63 63) u127 127),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5123,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u110 110),(R (R Z6347 u16 16) u80 80),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z460,Z3531,Z7528,Z460⟩,⟨Z1198,Z4528,Z1198,Z1198⟩,⟨Z1855,(R Z5323 u20 20),Z1855,Z1855⟩,⟨(R u113 Z2604 113),Z6880,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z563,Z3761,Z7781,Z563⟩,⟨Z1359,(R (R Z4783 u63 63) u127 127),Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z5499,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z7092,Z2841,Z2841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2852,(R Z7116 u24 24),(R u1 Z5 1)⟩,⟨Z569,Z3767,Z7800,Z569⟩,⟨Z1368,Z4801,Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z5517,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z3034 124),(R Z7341 u24 24),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4074,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1489 93),Z4986,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2266 u60 60),(R (R Z5749 u63 63) u127 127),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z302,Z3335,(R (R Z7458 u16 16) u80 80),Z302⟩,⟨Z1040,(R Z4260 u20 20),Z1040,Z1040⟩,⟨(R Z1733 u38 38),Z5133,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2490 49),(R Z6490 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z475,Z3542,Z7534,Z475⟩,⟨Z1230,(R (R Z4550 u63 63) u127 127),Z1230,Z1230⟩,⟨Z1860,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1860,Z1860⟩,⟨(R u113 Z2615 113),Z6903,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2882,(R (R Z7199 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z599,Z3826,Z599,Z599⟩,⟨Z1408,Z4839,Z1408,Z1408⟩,⟨Z2170,Z5572,Z2170,Z2170⟩⟩,⟨⟨Z176,(R u124 Z3091 124),(R (R Z7407 u16 16) u80 80),Z176⟩,⟨Z927,(R (R Z4120 u63 63) u127 127),Z927,Z927⟩,⟨(R u93 Z1529 93),(R (R Z5020 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u124 Z2285 124),(R (R Z5970 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z340,Z3393,(R (R Z7477 u16 16) u80 80),Z340⟩,⟨Z1114,Z4322,Z1114,Z1114⟩,⟨Z1789,Z5179,Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z6761,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z501,Z3614,(R Z7576 u24 24),Z501⟩,⟨Z1249,Z4656,Z1249,Z1249⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R Z5369 u20 20),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u124 Z2671 124),Z6946,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2934 113),Z7271,(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z3881,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1443 124),Z4904,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2199,Z5633,Z2199,Z2199⟩⟩,⟨⟨Z193,(R u126 Z3195 126),(R (R (R Z7425 u16 16) u24 24) u80 80),Z193⟩,⟨Z972,Z4167,Z972,Z972⟩,⟨(R u93 Z1581 93),(R Z5073 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2330 45),Z6290,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3439,Z7495,(R (R Z379 u16 16) u24 24)⟩,⟨Z1143,(R (R Z4419 u63 63) u127 127),Z1143,Z1143⟩,⟨Z1823,(R (R Z5234 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z6796,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z519,Z3647,(R Z7660 u24 24),Z519⟩,⟨Z1309,(R (R Z4707 u63 63) u127 127),Z1309,Z1309⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5418,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u126 Z2762 126),Z7035,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 (R u124 Z2985 124) 126),(R Z7308 u24 24),(R u1 Z91 1)⟩,⟨(R Z745 u16 16),Z4031,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1460,(R Z4945 u20 20),Z1460,Z1460⟩,⟨Z2237,Z5693,Z2237,Z2237⟩⟩,⟨⟨Z275,(R u126 Z3306 126),(R (R Z7441 u16 16) u80 80),Z275⟩,⟨Z1024,Z4210,Z1024,Z1024⟩,⟨Z1650,(R (R Z5101 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2452,(R (R Z6326 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R u1 Z408 1),Z3493,Z7516,(R u1 Z408 1)⟩,⟨Z1180,Z4486,Z1180,Z1180⟩,⟨Z1840,(R (R Z5276 u63 63) u127 127),Z1840,Z1840⟩,⟨(R u49 Z2577 49),Z6849,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z550,Z3724,Z7741,Z550⟩,⟨Z1347,Z4755,Z1347,Z1347⟩,⟨(R u103 Z2062 103),(R (R Z5453 u63 63) u127 127),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7078 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2864 u24 24),Z7174,(R u1 Z11 1)⟩,⟨Z579,Z3795,Z7829,Z579⟩,⟨Z1375,Z4809,Z1375,Z1375⟩,⟨Z2150,(R (R Z5531 u63 63) u127 127),Z2150,Z2150⟩⟩,⟨⟨Z146,(R u124 Z3079 124),Z7369,Z146⟩,⟨Z900,Z4083,Z900,Z900⟩,⟨(R u93 Z1494 93),Z4992,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2270,(R (R Z5778 u63 63) u127 127),Z2270,Z2270⟩⟩,⟨⟨Z314,Z3352,(R (R Z7462 u16 16) u80 80),Z314⟩,⟨(R u29 Z1050 29),(R Z4270 u20 20),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1737 u38 38),Z5142,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2494 49),Z6574,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z483,Z3574,Z7546,Z483⟩,⟨Z1234,Z4563,Z1234,Z1234⟩,⟨Z1864,(R Z5345 u20 20),Z1864,Z1864⟩,⟨Z2628,(R (R Z6932 u16 16) u80 80),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2887,(R Z7203 u24 24),(R u65 Z30 65)⟩,⟨Z606,Z3843,Z606,Z606⟩,⟨Z1412,Z4849,Z1412,Z1412⟩,⟨Z2177,Z5591,Z2177,Z2177⟩⟩,⟨⟨Z181,(R u124 Z3095 124),(R (R (R Z7411 u16 16) u24 24) u80 80),Z181⟩,⟨Z933,(R Z4126 u20 20),Z933,Z933⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5043,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2297 45),Z6026,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3408,(R (R Z7482 u16 16) u80 80),(R u103 Z344 103)⟩,⟨(R Z1119 u24 24),(R (R Z4365 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1798 103),(R Z5194 u20 20),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2516 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z505,Z3618,Z7611,Z505⟩,⟨Z1253,(R (R Z4670 u63 63) u127 127),Z1253,Z1253⟩,⟨(R u103 Z2008 103),(R Z5377 u20 20),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2677,Z6952,Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2967 u60 60) u62 62),(R (R Z7294 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3973,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1447,Z4911,Z1447,Z1447⟩,⟨Z2212,Z5639,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z221 65),(R u126 (R Z3206 u125 125) 126),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z221 65)⟩,⟨Z984,Z4175,Z984,Z984⟩,⟨(R u93 Z1593 93),(R Z5081 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z386,Z3455,Z7500,Z386⟩,⟨Z1147,Z4426,Z1147,Z1147⟩,⟨Z1827,Z5242,Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z6817,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z531,Z3660,(R Z7672 u24 24),Z531⟩,⟨Z1321,(R (R Z4720 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2048,Z5424,Z2048,Z2048⟩,⟨(R u102 Z2770 102),Z7054,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 Z2990 126),Z7313,(R u1 Z101 1)⟩,⟨Z767,(R (R Z4047 u63 63) u127 127),Z767,Z767⟩,⟨(R u29 Z1471 29),(R (R (R Z4951 u20 20) u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,(R (R Z5704 u63 63) u127 127),Z2242,Z2242⟩⟩,⟨⟨(R u102 Z282 102),Z3317,(R (R Z7445 u16 16) u80 80),(R u102 Z282 102)⟩,⟨Z1028,Z4215,Z1028,Z1028⟩,⟨(R Z1656 u80 80),Z5108,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2459 u16 16),(R (R Z6338 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u65 Z440 65),Z3500,Z7520,(R u65 Z440 65)⟩,⟨Z1184,Z4496,Z1184,Z1184⟩,⟨Z1848,Z5298,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z6855,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z556,Z3735,Z7753,Z556⟩,⟨Z1352,Z4764,Z1352,Z1352⟩,⟨(R u103 Z2066 103),(R (R Z5463 u63 63) u127 127),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2819 103),(R Z7083 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2868,(R (R Z7191 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z586 u16 16),Z3810,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1388,Z4822,Z1388,Z1388⟩,⟨Z2157,Z5538,Z2157,Z2157⟩⟩,⟨⟨Z163,(R u124 Z3083 124),(R (R (R Z7399 u16 16) u24 24) u80 80),Z163⟩,⟨(R Z906 u20 20),Z4100,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),Z5002,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2274 124),Z5839,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3359,(R (R Z7466 u16 16) u80 80),(R Z325 u39 39)⟩,⟨(R u93 Z1082 93),(R Z4290 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1753,Z5151,Z1753,Z1753⟩,⟨(R u49 Z2501 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z491,Z3585,Z7551,Z491⟩,⟨Z1238,Z4575,Z1238,Z1238⟩,⟨Z1868,(R Z5353 u20 20),Z1868,Z1868⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6937 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z2892,Z7208,Z35⟩,⟨(R Z613 u80 80),Z3852,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,Z4862,Z1419,Z1419⟩,⟨(R Z2184 u110 110),Z5598,(R Z2184 u110 110),(R Z2184 u110 110)⟩⟩,⟨⟨Z185,(R u124 Z3099 124),(R (R Z7415 u16 16) u80 80),Z185⟩,⟨(R Z958 u20 20),Z4143,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1553,(R Z5057 u20 20),Z1553,Z1553⟩,⟨(R u45 Z2302 45),Z6062,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z353,Z3417,(R (R Z7486 u16 16) u80 80),Z353⟩,⟨Z1131,Z4370,Z1131,Z1131⟩,⟨(R u103 Z1809 103),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z509,Z3633,(R Z7636 u24 24),Z509⟩,⟨(R u29 Z1273 29),Z4678,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u103 Z2012 103),(R Z5398 u20 20),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2720 113),Z6956,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2971 u62 62),(R (R Z7299 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R Z694 u16 16),Z4002,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1452 124),Z4926,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2223,Z5656,Z2223,Z2223⟩⟩,⟨⟨Z247,Z3264,(R (R (R Z7433 u16 16) u24 24) u80 80),Z247⟩,⟨Z1016,(R Z4190 u20 20),Z1016,Z1016⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5087 u20 20) u63 63) u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6307 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z395,Z3462,(R Z7506 u24 24),Z395⟩,⟨Z1167,Z4450,Z1167,Z1167⟩,⟨Z1831,(R (R Z5257 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u113 Z2553 113),(R Z6828 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z541,Z3690,Z7709,Z541⟩,⟨Z1327,Z4741,Z1327,Z1327⟩,⟨(R (R Z2052 u38 38) u39 39),Z5433,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u126 Z2775 126),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3019,Z7317,(R u65 Z115 65)⟩,⟨(R Z773 u80 80),Z4052,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z4965 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2247,(R (R Z5716 u63 63) u127 127),Z2247,Z2247⟩⟩,⟨⟨(R u102 Z288 102),Z3321,(R (R Z7450 u16 16) u80 80),(R u102 Z288 102)⟩,⟨Z1032,Z4234,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5120,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,(R (R Z6343 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u65 Z452 65),Z3506,Z7525,(R u65 Z452 65)⟩,⟨Z1195,(R (R Z4512 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1852,(R (R Z5309 u63 63) u127 127),Z1852,Z1852⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z560,Z3758,Z7770,Z560⟩,⟨Z1356,Z4773,Z1356,Z1356⟩,⟨(R u102 Z2072 102),Z5490,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u103 Z2832 103),Z7088,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2875,(R (R Z7195 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z591 u16 16),Z3816,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1400,Z4831,Z1400,Z1400⟩,⟨Z2161,(R (R Z5550 u63 63) u127 127),Z2161,Z2161⟩⟩,⟨⟨(R Z167 u20 20),(R u124 Z3087 124),(R (R Z7403 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z921,Z4107,Z921,Z921⟩,⟨(R u29 Z1506 29),(R (R Z5011 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2280 124),(R (R Z5856 u63 63) u127 127),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u103 Z333 103),Z3378,(R (R Z7472 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1101,(R (R (R Z4311 u20 20) u63 63) u127 127),Z1101,Z1101⟩,⟨Z1765,Z5173,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6753,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z3593,Z7559,Z497⟩,⟨Z1243,Z4650,Z1243,Z1243⟩,⟨(R u102 Z1962 102),(R Z5359 u20 20),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z2662 124),(R (R Z6942 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2921 113),(R Z7227 u24 24),(R u1 Z39 1)⟩,⟨(R Z617 u80 80),Z3861,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4888 u63 63) u127 127),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2189,Z5610,Z2189,Z2189⟩⟩,⟨⟨Z189,(R u124 Z3103 124),(R (R Z7421 u16 16) u80 80),Z189⟩,⟨Z967,Z4152,Z967,Z967⟩,⟨(R u29 Z1564 29),Z5063,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),(R (R Z6175 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z366,Z3430,Z7490,Z366⟩,⟨Z1135,Z4398,Z1135,Z1135⟩,⟨Z1819,Z5217,Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z513,Z3641,(R Z7645 u24 24),Z513⟩,⟨(R u93 Z1292 93),(R (R Z4691 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),(R Z5404 u20 20),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2757 u38 38),(R Z6971 u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z2978 126),(R (R Z7304 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4012,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1456,(R Z4939 u20 20),Z1456,Z1456⟩,⟨Z2230,Z5666,Z2230,Z2230⟩⟩,⟨⟨Z261,(R u126 (R u124 Z3302 124) 126),(R (R Z7437 u16 16) u80 80),Z261⟩,⟨Z1020,Z4202,Z1020,Z1020⟩,⟨(R (R Z1632 u16 16) u24 24),Z5092,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6314 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z403 u80 80),Z3467,(R Z7511 u24 24),(R Z403 u80 80)⟩,⟨Z1175,(R (R Z4467 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1835,Z5263,Z1835,Z1835⟩,⟨(R u113 Z2557 113),Z6841,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z545,Z3710,Z7733,Z545⟩,⟨Z1341,(R (R Z4750 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u103 (R u102 Z2058 102) 103),Z5443,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7074 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3025 u63 63),(R Z7332 u24 24),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4059 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1484 93),Z4973,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2255,(R (R Z5737 u63 63) u127 127),Z2255,Z2255⟩⟩,⟨⟨(R u102 Z292 102),Z3326,(R (R Z7454 u16 16) u80 80),(R u102 Z292 102)⟩,⟨Z1036,(R (R Z4251 u63 63) u127 127),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5126 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6358,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z465,Z3533,Z7529,Z465⟩,⟨Z1199,Z4534,Z1199,Z1199⟩,⟨Z1856,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6882,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z564,Z3762,Z7786,Z564⟩,⟨Z1360,(R Z4786 u20 20),Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R (R Z5502 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2842,Z7093,Z2842,Z2842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2854,(R Z7117 u24 24),(R u1 Z7 1)⟩,⟨Z573,Z3773,Z7802,Z573⟩,⟨Z1369,Z4802,Z1369,Z1369⟩,⟨Z2133,(R (R Z5520 u63 63) u127 127),Z2133,Z2133⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z3035 124),(R Z7342 u24 24),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4078,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1490 93),Z4987,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2267 u60 60),(R (R Z5773 u63 63) u127 127),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z305,Z3337,(R (R Z7459 u16 16) u80 80),Z305⟩,⟨Z1041,(R Z4262 u20 20),Z1041,Z1041⟩,⟨(R Z1734 u38 38),(R (R Z5137 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2491 49),Z6511,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z476,Z3564,Z7536,Z476⟩,⟨Z1231,(R (R Z4551 u63 63) u127 127),Z1231,Z1231⟩,⟨Z1861,(R Z5340 u20 20),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2883,(R (R Z7200 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z600,Z3829,Z600,Z600⟩,⟨Z1409,Z4843,Z1409,Z1409⟩,⟨Z2171,(R (R Z5576 u63 63) u127 127),Z2171,Z2171⟩⟩,⟨⟨Z177,(R u124 Z3092 124),(R (R Z7408 u16 16) u80 80),Z177⟩,⟨Z930,Z4122,Z930,Z930⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5037,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u124 Z2287 124),Z5990,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3394,(R (R Z7478 u16 16) u80 80),(R u103 Z341 103)⟩,⟨(R Z1116 u24 24),Z4325,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1791 u39 39),(R (R Z5182 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),Z6763,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z502,Z3615,(R Z7577 u24 24),Z502⟩,⟨Z1250,Z4659,Z1250,Z1250⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R (R Z5372 u20 20) u63 63) u127 127),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u124 Z2672 124),Z6948,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2942 u125 125),Z7277,(R u1 Z44 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3888,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1444,(R Z4905 u20 20),Z1444,Z1444⟩,⟨Z2209,Z5634,Z2209,Z2209⟩⟩,⟨⟨Z194,(R u126 Z3199 126),(R (R (R Z7426 u16 16) u24 24) u80 80),Z194⟩,⟨Z979,Z4168,Z979,Z979⟩,⟨(R u93 Z1582 93),(R Z5075 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z380,Z3451,Z7496,Z380⟩,⟨Z1144,(R (R Z4420 u63 63) u127 127),Z1144,Z1144⟩,⟨Z1824,Z5237,Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z6797,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z522,Z3649,(R Z7666 u24 24),Z522⟩,⟨Z1310,(R (R Z4708 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5419,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2764,Z7039,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z2987 124),Z7309,(R u1 Z92 1)⟩,⟨(R Z746 u16 16),Z4032,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1468 29),(R Z4946 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,Z5694,Z2238,Z2238⟩⟩,⟨⟨Z276,(R u124 Z3307 124),(R (R Z7442 u16 16) u80 80),Z276⟩,⟨Z1025,Z4211,Z1025,Z1025⟩,⟨(R Z1653 u80 80),Z5102,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2456,(R (R Z6330 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨(R u1 Z414 1),Z3495,Z7517,(R u1 Z414 1)⟩,⟨Z1181,Z4487,Z1181,Z1181⟩,⟨Z1845,Z5292,Z1845,Z1845⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z551,Z3726,Z7742,Z551⟩,⟨Z1348,Z4757,Z1348,Z1348⟩,⟨(R u103 Z2063 103),Z5457,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z2810 u39 39),(R (R Z7080 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2865 u24 24),(R (R Z7188 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z580,Z3797,Z7831,Z580⟩,⟨Z1380,(R (R Z4812 u63 63) u127 127),Z1380,Z1380⟩,⟨Z2151,Z5532,Z2151,Z2151⟩⟩,⟨⟨Z148,(R u124 Z3080 124),Z7376,Z148⟩,⟨Z901,Z4094,Z901,Z901⟩,⟨(R u93 Z1496 93),Z4996,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2271 124),(R (R Z5782 u63 63) u127 127),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3353,(R (R Z7463 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R u93 Z1070 93),(R Z4274 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1749 102),Z5143,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2496 49),Z6626,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z486,Z3575,Z7547,Z486⟩,⟨Z1235,Z4564,Z1235,Z1235⟩,⟨Z1865,(R Z5347 u20 20),Z1865,Z1865⟩,⟨(R Z2649 u60 60),(R (R Z6933 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2888,Z7204,(R u65 Z31 65)⟩,⟨Z607,Z3847,Z607,Z607⟩,⟨Z1413,Z4852,Z1413,Z1413⟩,⟨Z2178,Z5593,Z2178,Z2178⟩⟩,⟨⟨Z182,(R u124 Z3096 124),(R (R Z7412 u16 16) u80 80),Z182⟩,⟨Z934,Z4130,Z934,Z934⟩,⟨(R u93 Z1534 93),(R (R Z5046 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2298 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3412,(R (R Z7483 u16 16) u80 80),(R u103 Z345 103)⟩,⟨(R Z1121 u24 24),(R (R Z4366 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1799,(R Z5198 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2517 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z506,Z3619,Z7617,Z506⟩,⟨Z1254,(R (R Z4671 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u103 Z2009 103),(R Z5378 u20 20),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2968 u60 60) u62 62),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u65 Z64 65)⟩,⟨Z671,Z3975,Z671,Z671⟩,⟨(R u124 Z1448 124),Z4916,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2217,(R (R Z5642 u63 63) u127 127),Z2217,Z2217⟩⟩,⟨⟨(R u65 Z226 65),(R u126 (R (R Z3207 u110 110) u125 125) 126),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z226 65)⟩,⟨Z985,(R (R Z4186 u63 63) u127 127),Z985,Z985⟩,⟨(R Z1604 u127 127),(R Z5082 u20 20),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2386 45),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z389,Z3456,(R Z7502 u24 24),Z389⟩,⟨Z1148,Z4430,Z1148,Z1148⟩,⟨Z1828,(R (R Z5246 u63 63) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R Z6819 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z533,Z3661,(R Z7686 u24 24),Z533⟩,⟨Z1322,Z4733,Z1322,Z1322⟩,⟨Z2049,(R (R Z5430 u63 63) u127 127),Z2049,Z2049⟩,⟨(R u126 Z2771 126),(R Z7056 u24 24),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 Z2991 126),Z7314,(R u1 Z102 1)⟩,⟨Z768,(R (R Z4048 u63 63) u127 127),Z768,Z768⟩,⟨(R u29 Z1472 29),Z4954,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,Z5710,Z2243,Z2243⟩⟩,⟨⟨(R u102 Z283 102),Z3318,(R (R Z7446 u16 16) u80 80),(R u102 Z283 102)⟩,⟨Z1029,Z4226,Z1029,Z1029⟩,⟨(R Z1657 u80 80),Z5111,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2460 u16 16),(R (R Z6339 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R u65 Z441 65),Z3501,Z7521,(R u65 Z441 65)⟩,⟨Z1186,Z4498,Z1186,Z1186⟩,⟨Z1849,Z5299,Z1849,Z1849⟩,⟨(R u49 Z2588 49),Z6856,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z557,Z3737,Z7758,Z557⟩,⟨Z1353,(R (R Z4767 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u102 Z2067 102),Z5469,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2820,Z7084,Z2820,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2870,(R (R Z7192 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z587 u16 16),Z3811,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1389,(R (R Z4825 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2158,(R (R Z5541 u63 63) u127 127),Z2158,Z2158⟩⟩,⟨⟨(R Z164 u20 20),(R u124 Z3084 124),(R (R Z7400 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R Z907 u20 20),Z4102,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),Z5005,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2276 124),(R (R Z5842 u63 63) u127 127),(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z328,Z3372,(R (R Z7467 u16 16) u80 80),Z328⟩,⟨(R u93 Z1083 93),(R Z4294 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1755 102),Z5152,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2502 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z492,Z3587,Z7553,Z492⟩,⟨Z1239,Z4576,Z1239,Z1239⟩,⟨Z1869,(R Z5356 u20 20),Z1869,Z1869⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6938 u16 16) u80 80),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2893,Z7209,(R u1 Z36 1)⟩,⟨(R Z614 u80 80),Z3854,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z4863,Z1425,Z1425⟩,⟨(R Z2185 u110 110),Z5603,(R Z2185 u110 110),(R Z2185 u110 110)⟩⟩,⟨⟨Z186,(R u124 Z3100 124),(R (R Z7416 u16 16) u80 80),Z186⟩,⟨(R Z959 u20 20),Z4146,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1554 29),Z5058,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2304 45),Z6098,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z354,Z3422,(R (R Z7487 u16 16) u80 80),Z354⟩,⟨Z1132,Z4378,Z1132,Z1132⟩,⟨(R u103 Z1810 103),Z5210,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2522,(R (R Z6784 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z510,Z3635,(R Z7640 u24 24),Z510⟩,⟨(R u93 Z1281 93),Z4679,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),(R Z5399 u20 20),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2731 u101 101) u125 125),Z6957,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2972 u60 60) u62 62),(R (R Z7300 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z695 u16 16),Z4003,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1453,Z4930,Z1453,Z1453⟩,⟨Z2224,Z5658,Z2224,Z2224⟩⟩,⟨⟨Z249,Z3284,(R (R Z7434 u16 16) u80 80),Z249⟩,⟨Z1017,(R Z4191 u20 20),Z1017,Z1017⟩,⟨(R Z1629 u16 16),Z5088,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2412 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z398,Z3463,(R Z7507 u24 24),Z398⟩,⟨(R Z1169 u24 24),Z4454,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1832,Z5258,Z1832,Z1832⟩,⟨(R u113 Z2554 113),Z6830,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z542,Z3691,Z7711,Z542⟩,⟨Z1328,Z4744,Z1328,Z1328⟩,⟨(R (R Z2053 u38 38) u39 39),Z5436,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u102 Z2776 102),(R (R Z7071 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3020 u60 60) u63 63),Z7318,(R u65 Z116 65)⟩,⟨(R Z774 u80 80),Z4054,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1476 29),Z4968,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2249,Z5732,Z2249,Z2249⟩⟩,⟨⟨(R u102 Z289 102),Z3323,(R (R Z7451 u16 16) u80 80),(R u102 Z289 102)⟩,⟨Z1033,Z4238,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5121,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,(R (R Z6345 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z455,Z3527,Z7526,Z455⟩,⟨Z1196,Z4526,Z1196,Z1196⟩,⟨Z1853,(R Z5314 u20 20),Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6868,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z561,Z3759,Z7775,Z561⟩,⟨Z1357,Z4774,Z1357,Z1357⟩,⟨Z2073,(R (R Z5493 u63 63) u127 127),Z2073,Z2073⟩,⟨(R Z2835 u127 127),Z7089,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2878,(R (R Z7196 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z593,Z3818,Z593,Z593⟩,⟨Z1403,Z4834,Z1403,Z1403⟩,⟨Z2162,Z5566,Z2162,Z2162⟩⟩,⟨⟨Z172,(R u124 Z3088 124),(R (R Z7404 u16 16) u80 80),Z172⟩,⟨Z923,(R (R Z4117 u63 63) u127 127),Z923,Z923⟩,⟨(R u29 Z1508 29),Z5014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2282 124),(R (R Z5859 u63 63) u127 127),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z334,Z3382,(R (R Z7473 u16 16) u80 80),Z334⟩,⟨Z1102,(R (R (R Z4312 u20 20) u63 63) u127 127),Z1102,Z1102⟩,⟨(R Z1786 u39 39),Z5174,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2509 113),Z6754,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z498,Z3594,Z7560,Z498⟩,⟨Z1244,Z4651,Z1244,Z1244⟩,⟨(R u102 Z1963 102),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z2663 124),(R (R Z6943 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2927 113),(R Z7237 u24 24),(R u1 Z40 1)⟩,⟨Z618,Z3866,Z618,Z618⟩,⟨Z1440,(R (R Z4893 u63 63) u127 127),Z1440,Z1440⟩,⟨Z2191,Z5611,Z2191,Z2191⟩⟩,⟨⟨Z190,(R u124 Z3104 124),(R (R Z7422 u16 16) u80 80),Z190⟩,⟨Z969,Z4162,Z969,Z969⟩,⟨(R u29 Z1565 29),Z5066,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2321 109),(R Z6187 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3433,Z7491,(R (R Z374 u16 16) u24 24)⟩,⟨Z1136,Z4402,Z1136,Z1136⟩,⟨Z1820,(R (R Z5221 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z515,Z3642,(R Z7651 u24 24),Z515⟩,⟨(R u93 Z1293 93),(R (R Z4692 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R (R Z5407 u20 20) u63 63) u127 127),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R (R Z2758 u38 38) u62 62),(R Z6981 u24 24),(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z2979 126),(R (R Z7305 u16 16) u80 80),Z88⟩,⟨(R (R Z721 u80 80) u110 110),Z4022,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u124 Z1457 124),(R Z4940 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2232,(R (R Z5671 u63 63) u127 127),Z2232,Z2232⟩⟩,⟨⟨Z264,(R u126 (R u124 Z3303 124) 126),(R (R Z7438 u16 16) u80 80),Z264⟩,⟨Z1021,Z4203,Z1021,Z1021⟩,⟨Z1637,Z5095,Z1637,Z1637⟩,⟨Z2435,(R (R Z6315 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R Z404 u80 80),Z3488,Z7512,(R Z404 u80 80)⟩,⟨Z1177,(R (R Z4468 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1836,Z5264,Z1836,Z1836⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z546,Z3715,Z7734,Z546⟩,⟨Z1343,Z4751,Z1343,Z1343⟩,⟨(R u103 (R u102 Z2059 102) 103),Z5447,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2787,(R (R Z7075 u16 16) u80 80),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3028 124),(R Z7336 u24 24),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4063,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z4978 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2257,Z5738,Z2257,Z2257⟩⟩,⟨⟨(R u102 Z293 102),Z3327,(R (R Z7455 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1037,(R (R Z4252 u63 63) u127 127),Z1037,Z1037⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5127,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6374,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z466,Z3536,Z7530,Z466⟩,⟨Z1200,Z4536,Z1200,Z1200⟩,⟨Z1857,(R Z5328 u20 20),Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3763,Z7790,Z565⟩,⟨Z1362,(R Z4789 u20 20),Z1362,Z1362⟩,⟨(R u109 Z2115 109),(R (R Z5505 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z7094,Z2843,Z2843⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40164 ok40164)
