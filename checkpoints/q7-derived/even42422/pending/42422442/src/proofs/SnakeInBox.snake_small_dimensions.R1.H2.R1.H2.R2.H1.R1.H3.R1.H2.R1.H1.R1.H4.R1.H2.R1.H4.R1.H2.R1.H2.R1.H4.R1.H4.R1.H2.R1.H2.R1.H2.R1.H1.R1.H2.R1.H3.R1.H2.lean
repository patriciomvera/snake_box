import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s29088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 122606218043535) (lf 98964502642704) (lf 122606218043535) (lf 122606218043535)) (node (lf 7010591510958326464662) (lf 7822239236948668891180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 6789077433839769534472) (lf 1876131) (lf 1876131))) (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 783709904489005080) (lf 57728185999399) (lf 57728185999399)) (node (lf 8523341855) (lf 963869284760207412) (lf 8523341855) (lf 8523341855)) (node (lf 15638233256) (lf 118757322850326) (lf 15638233256) (lf 15638233256))) (node (node (lf 26939175837705) (lf 954857684640227372) (lf 26939175837705) (lf 26939175837705)) (node (lf 130303739125925) (lf 783712104586002460) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958087) (lf 828747552714588168) (lf 1958087) (lf 1958087)) (node (lf 69826975031351) (lf 7969876236634862157862) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615582834823) (lf 1335422) (lf 100615582834823) (lf 100615582834823)) (node (lf 97318457409704) (lf 105563719991326) (lf 97318457409704) (lf 97318457409704)) (node (lf 9076798002144061472918) (lf 15838961772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 29140078338053) (lf 14227767312) (lf 29140078338053) (lf 29140078338053)) (node (lf 35737953443865) (lf 117659287601196) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315693637) (lf 7969822176946659196936) (lf 7315693637) (lf 7315693637))) (node (node (lf 83572078723204) (lf 10939662352) (lf 83572078723204) (lf 83572078723204)) (node (lf 92919941079177) (lf 954846689523990552) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 12214599734) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941733) (lf 108862791794726) (lf 1941733) (lf 1941733))) (node (node (lf 46731190509587) (lf 98960878764067) (lf 46731190509587) (lf 46731190509587)) (node (lf 61026049777679) (lf 105563585773596) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 882790748511567884) (lf 1744981) (lf 1744981)) (lf 115457138711704186634747966)) (node (node (lf 31337759301653) (lf 774704900767711248) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339638579237) (lf 6715389554328785485864) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311374647448) (lf 1062939682415673380) (lf 119311374647448) (lf 119311374647448)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 7822122132363240767512) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 864792845495894168) (lf 864786792409727022) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7449944167) (lf 118756651761676) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559941) (lf 85768349966364) (lf 15944059559941) (lf 15944059559941)) (node (lf 128104984289417) (lf 6198817663272125448220) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 12885934144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856946281) (lf 129754720993336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (node (lf 131404458745999) (lf 10469769244) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704738771141) (lf 1044920335231418382) (lf 134704738771141) (lf 134704738771141)) (lf 3293443)) (node (node (lf 101715094462601) (lf 954849988058529808) (lf 101715094462601) (lf 101715094462601)) (node (lf 99517816152213) (lf 100066832859176) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321693) (lf 1071953478740197424) (lf 6510321693) (lf 6510321693)) (lf 3440941))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 7895963151853741735960) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362575925) (lf 11677859886) (lf 4362575925) (lf 4362575925)) (node (lf 16577781927) (lf 140747018862606) (lf 16577781927) (lf 16577781927))) (node (node (lf 25839664226311) (lf 10603749406) (lf 25839664226311) (lf 25839664226311)) (node (lf 15772016811) (lf 6420241642551826022428) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 14362083414) (lf 40136939708425) (lf 40136939708425)) (node (lf 16309182643) (lf 134154915053656) (lf 16309182643) (lf 16309182643))) (node (node (lf 17044108140563) (lf 14362894422) (lf 17044108140563) (lf 17044108140563)) (node (lf 26941055115281) (lf 7822194193255813709854) (lf 26941055115281) (lf 26941055115281)) (node (lf 103366625961301253300994070) (lf 891797948437413910) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3293453)) (node (node (lf 1269899) (lf 954857684640038928) (lf 1269899) (lf 1269899)) (node (lf 65424633258023) (lf 92367433236520) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585337444088922200) (lf 1044953871208480856) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3408183)))) (node (node (node (node (lf 548871) (lf 3293509) (lf 548871) (lf 548871)) (node (lf 999903581552459918) (lf 12214255632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9076653869361651826838) (lf 7822284272944942678060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 101164197019656) (lf 1892515) (lf 1892515))) (node (node (lf 22541666230281) (lf 3441023) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 810731502253277208) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292335) (lf 12080513076) (lf 12819292335) (lf 12819292335)) (node (lf 16040943787) (lf 9076590800270807924758) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225005488064806920) (lf 13087637548) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 130303739076749) (lf 810733699665920028) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958031) (lf 1062934733338279944) (lf 1958031) (lf 1958031)) (node (lf 135805928259766) (lf 7969885260326791331908) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118208171532435) (lf 711652306021711888) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466419) (lf 954849988864278558) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 16510050422) (lf 48934106603545) (lf 48934106603545)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 786448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288719541) (lf 94566456492076) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778560549) (lf 7969885227341442498568) (lf 6778560549) (lf 6778560549))) (node (node (lf 92369178402948) (lf 13087260688) (lf 92369178402948) (lf 92369178402948)) (node (lf 128104984289447) (lf 954846691403137048) (lf 128104984289447) (lf 128104984289447)) (node (lf 140750441922744) (lf 12885491776) (lf 140750441922744) (lf 140750441922744)) (node (lf 1957999) (lf 101166881374256) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 100062001127478) (lf 29139004465157) (lf 29139004465157)) (node (lf 91277957943850287122137102) (lf 10469572636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1062934733606715404) (lf 64327135043605) (lf 64327135043605)) (lf 70927023743073)) (node (node (lf 48932092846103) (lf 864776894657298448) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638464533) (lf 774711501327269928) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 882796796832153638) (lf 778333) (lf 778333)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 702645113209454616) (lf 30239724216359) (lf 30239724216359)) (node (lf 1007677) (lf 95665028399150) (lf 1007677) (lf 1007677)) (node (lf 7986864231) (lf 7969786150348663422988) (lf 7986864231) (lf 7986864231))) (node (node (lf 80999653353768227677749252) (lf 13087506460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8560081976655523119240) (lf 7822131141761518780444) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026937276495052932) (lf 786504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722695729) (lf 108864805060676) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136316053) (lf 107215269642304) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651726) (lf 10470015004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070630109380) (lf 10403086356) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3449251)) (node (node (lf 119307280490633) (lf 774711497837576208) (lf 119307280490633) (lf 119307280490633)) (node (lf 134702591025317) (lf 92366493515816) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620447) (lf 891820488761327684) (lf 8523620447) (lf 8523620447)) (lf 3408175))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 6420241640352802766872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094074909) (lf 819754096684089396) (lf 4094074909) (lf 4094074909)) (node (lf 62129453998121) (lf 8781442890692871716878) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961448974183116652550) (lf 107212987940894) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941055082509) (lf 7822194192156302082076) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 917600) (lf 57730333745221) (lf 57730333745221)) (node (lf 1675403390463279156) (lf 135255500439656) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 47830836387863) (lf 786467) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672337) (lf 774706005782396958) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 11007123492) (lf 122610110881991) (lf 122610110881991)) (lf 3375377)) (node (node (lf 10478164998020038606868) (lf 819750793317302288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 93696104730989123407855638) (lf 6641611587432091074604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 1099005862830047336) (lf 942181) (lf 942181)) (lf 3277113)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 12885426192) (lf 352291) (lf 352291)) (node (lf 31339772813353) (lf 105564659515436) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990851) (lf 127552476479496) (lf 1990851) (lf 1990851))) (node (node (lf 79791760533807327459983364) (lf 107212987154448) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 100065759117336) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 864791192469504054) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13429734148749317144620) (lf 108862657576996) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 963865983540641827) (lf 12013707411) (lf 12013707411)) (node (lf 1062944631225090188) (lf 7822239228152575868956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 698136016963354636) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 8560262136579375169606) (lf 1040507) (lf 1040507))) (node (node (lf 6715326495144419672198) (lf 819738698689216528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332425) (lf 17180917883) (lf 53332287332425) (lf 53332287332425)) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 5829873772398985314328) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115288719513) (lf 7896017207143898185774) (lf 106115288719513) (lf 106115288719513)) (node (lf 15638241445) (lf 8781623031379431981064) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 101716705222821) (lf 963853890657894424) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 954868682575216704) (lf 581699) (lf 581699)) (node (lf 69826572574767) (lf 130853695766576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840614172431630340) (lf 107215269199936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015240155303) (lf 954848890426392604) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974708232082422267924) (lf 698140415144149006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2105536)) (node (node (lf 48932092846089) (lf 10469212176) (lf 48932092846089) (lf 48932092846089)) (node (lf 64324987297813) (lf 7895990182247599030312) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007711) (lf 1071947981182058534) (lf 1007711) (lf 1007711)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 7895918115857467949080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 94905178124558540946620442) (lf 116559910174766) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6912794663) (lf 8559964868217642598414) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 774708756708950046) (lf 11610988683) (lf 11610988683)) (node (lf 1400875) (lf 86871887822876) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 117661971955796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13577380161132188991536) (lf 118760544075846) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 117110136283269) (lf 589891) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622125) (lf 756691603649003550) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098997070629994644) (lf 882790749048438804) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178761)) (node (node (lf 972861642219094152) (lf 92366493253648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1098979476296319140) (lf 116559507521576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8523603999) (lf 1071964473856475204) (lf 8523603999) (lf 8523603999)) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 774702705234247704) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592303) (lf 954862082686779444) (lf 4362592303) (lf 4362592303)) (node (lf 13282128667113555558440) (lf 118757188632596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911367) (lf 107213658587176) (lf 96217938911367) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 94568469331996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101532535098123534344) (lf 698134917183275016) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16443662549) (lf 135256305746036) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447049751) (lf 10939777120) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446929) (lf 783713204097630238) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804250415255) (lf 12349300792) (lf 135804250415255) (lf 135804250415255)) (lf 3490065)) (node (node (lf 10537353356) (lf 95665028186128) (lf 10537353356) (lf 10537353356)) (node (lf 101717107859607) (lf 783720900679024684) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 1153056754939986038) (lf 942183) (lf 942183)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 7516782608) (lf 1400995) (lf 1400995)) (node (lf 31339772715033) (lf 954857686519414828) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869320014209028) (lf 13086818320) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 89462576903014139050622984) (lf 864774697781821464) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11806492703664705568816) (lf 963870383332311094) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1639371844329701420) (lf 140748495257636) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 7748434236364146507923) (lf 95665028358190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 819740902544556060) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 738675560435449868) (lf 14295916691) (lf 14295916691)) (node (lf 2097388) (lf 8781713147352444665944) (lf 2097388) (lf 2097388))) (node (node (lf 7896026205551489900678) (lf 10200743952) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16308953267) (lf 86869875097630) (lf 16308953267) (lf 16308953267)) (node (lf 12691760790363645214744) (lf 882795697320525860) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 6641530511643681980440) (lf 99517413499013) (lf 99517413499013)) (node (lf 101716973658265) (lf 7084369475098456277038) (lf 101716973658265) (lf 101716973658265)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 783715955829489692) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 83571340214296) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630403) (lf 12885688384) (lf 1630403) (lf 1630403)) (node (lf 13503584176538450182190) (lf 107764488110136) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117108257235091) (lf 105564055928896) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458762415) (lf 963856089681149980) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311307530389) (lf 792718756098211854) (lf 119311307530389) (lf 119311307530389)) (lf 3219847)) (node (node (lf 10330573028832560971784) (lf 783713199668314128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93091568025198314593222676) (lf 810740296735686696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1826971) (lf 882802294390292528) (lf 1826971) (lf 1826971)) (lf 3457321))) (node (node (node (lf 1543577607) (lf 3260777) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 6346436649659320827928) (lf 127005338443943) (lf 127005338443943)) (node (lf 1466539) (lf 963865986225324078) (lf 1466539) (lf 1466539)) (node (lf 15638257831) (lf 108861181181966) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 86867861594142) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745468587) (lf 7822176177757792567324) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 116556689047636) (lf 14430036103) (lf 14430036103)) (node (lf 16577896691) (lf 135253218738246) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230218758660702340) (lf 116555749425219) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622097) (lf 92369580261406) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254295) (lf 10403102742) (lf 65426915254295) (lf 65426915254295)) (lf 3326217)) (node (node (lf 253979) (lf 810742494416699408) (lf 253979) (lf 253979)) (node (lf 1499191) (lf 117659019165736) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695256) (lf 1071965573368102982) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 7084333434206809341976) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309023) (lf 116560312827956) (lf 4228309023) (lf 4228309023)) (node (lf 128108541542568) (lf 91269531746326) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 783713206178758790) (lf 878297596391964716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 90673421238059478307602444) (lf 783712101901647900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1941645) (lf 10402988040) (lf 1941645) (lf 1941645)) (node (lf 16443416757) (lf 9445525689442251440164) (lf 16443416757) (lf 16443416757))) (node (node (lf 118207768879251) (lf 1597552) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 819742000042917918) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061571270) (lf 13288824902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277077)) (node (node (lf 10551960965571011592206) (lf 98960878764048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 135801968418967) (lf 810742498443296812) (lf 135801968418967) (lf 135801968418967)) (node (lf 106994141370981130044981282) (lf 78074452492296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 855771350710796430) (lf 864791188308672528) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9076653869361651925158) (lf 819749697698054188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 90169080578056) (lf 1925351) (lf 1925351))) (node (node (lf 13745036271623) (lf 3359103) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 783709905562746904) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 98963563479092) (lf 12953575607) (lf 12953575607)) (node (lf 7449976939) (lf 135249997512726) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035244958226898321416) (lf 94565516541987) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318390243469) (lf 95667980976156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630351) (lf 882790748243132424) (lf 1630351) (lf 1630351)) (node (lf 135805995245751) (lf 8560262118987189125158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118207768879239) (lf 1032259) (lf 118207768879239) (lf 118207768879239)) (node (lf 105564995961004) (lf 864777998329970718) (lf 105564995961004) (lf 105564995961004)) (node (lf 9076798001593970114710) (lf 15973179502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 116556688949264) (lf 55528894341157) (lf 55528894341157)) (node (lf 11511056563710617616424) (lf 963864886713696300) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605))) (node (node (lf 92368171745412) (lf 286736) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402149) (lf 83570400493592) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197695665) (lf 100064014630966) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676909) (lf 118758396592166) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004497941) (lf 107214464090164) (lf 29139004497941) (lf 29139004497941)) (node (lf 91276186993368266130636814) (lf 864776898818342940) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327403610181) (lf 891797947766325260) (lf 64327403610181) (lf 64327403610181)) (lf 115457138711704186634616894)) (node (node (lf 48929945346069) (lf 783712100156669968) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638579221) (lf 774711499716657192) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311374647448) (lf 1071946881670430756) (lf 119311374647448) (lf 119311374647448)) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 702645111196188696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 864792845361676440) (lf 864786793483468846) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 7986815079) (lf 130851279847436) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740152582149) (lf 89620667564060) (lf 24740152582149) (lf 24740152582149)) (node (lf 128105521160329) (lf 6346391615862070296604) (lf 128105521160329) (lf 128105521160329)) (node (lf 11953940565910645915652) (lf 116555749425224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856946225) (lf 130854232637496) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010555477762724118670) (lf 85770363469852) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311307415701) (lf 1062934733740933134) (lf 119311307415701) (lf 119311307415701)) (lf 3318163)) (node (node (lf 119307280507017) (lf 86868935032848) (lf 119307280507017) (lf 119307280507017)) (node (lf 134702322573477) (lf 864783493874843688) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820701) (lf 891813891691561016) (lf 6241820701) (lf 6241820701)) (lf 3457325))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 127005875298439) (lf 756688306724732952) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575917) (lf 95665968250926) (lf 4362575917) (lf 4362575917)) (node (lf 15503777959) (lf 6789194530728616263694) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 13087522846) (lf 25840603766799) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 6641602571436743295004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 14362214486) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108019665060905138) (lf 135254426697816) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 47830433718291) (lf 117660831432790) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695672361) (lf 774706003769131038) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 1044920335768289302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 1286173) (lf 94565516541968) (lf 1286173) (lf 1286173)) (node (lf 65424633258007) (lf 11275206696) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585337444088905816) (lf 1071975468972752984) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 100064014286864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9076653868811560468630) (lf 7896071249239915102252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 107761266884616) (lf 1990891) (lf 1990891))) (node (node (lf 40133852274697) (lf 3473791) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 98966247473176) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292319) (lf 12080627764) (lf 12819292319) (lf 12819292319)) (node (lf 130857723322538) (lf 91270471270436) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 1225005488064790536) (lf 94566456066083) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 792728653582860428) (lf 810733701276532764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966907023) (lf 1071941932593037320) (lf 14966907023) (lf 14966907023)) (node (lf 135805928128694) (lf 8560181070686570725444) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 100615985488007) (lf 774702701744422928) (lf 100615985488007) (lf 100615985488007)) (node (lf 3691421747) (lf 116558836432926) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 16509788278) (lf 53332287348809) (lf 53332287348809)) (lf 3440925))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 917520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 101717107974313) (lf 11543642156) (lf 101717107974313) (lf 101717107974313)) (node (lf 15906709733) (lf 8560181037701221892104) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 107212584845336) (lf 1138699) (lf 1138699)) (node (lf 101716168335497) (lf 116558433779736) (lf 101716168335497) (lf 101716168335497)) (node (lf 140750441922736) (lf 105561572573248) (lf 140750441922736) (lf 140750441922736)) (node (lf 69826572574827) (lf 108863462883376) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46731190509573) (lf 12214362166) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318524510375) (lf 85770363273244) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632900) (lf 1071941932861472780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 70927023743041)) (node (node (lf 31337759285257) (lf 85766739034128) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325255864357) (lf 774711502401011752) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 891803996086911014) (lf 761939) (lf 761939)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 6346391613663047041048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516147) (lf 11677532206) (lf 516147) (lf 516147)) (node (lf 7449927751) (lf 82472901722126) (lf 7449927751) (lf 7449927751))) (node (node (lf 9887652990688889487364) (lf 89620667678748) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8560118005452542083208) (lf 7895918118056491204636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 917576) (lf 1630279) (lf 1630279)) (node (lf 70926084153393) (lf 118760409858116) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 99516339626117) (lf 116561319460936) (lf 99516339626117) (lf 99516339626117)) (node (lf 8781505959783715618958) (lf 6346436652957855711262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 972894631594852500) (lf 738675560972320788) (lf 972894631594852500) (lf 972894631594852500)) (lf 3482023)) (node (node (lf 119309428007061) (lf 783718697226534928) (lf 119309428007061) (lf 119309428007061)) (node (lf 134702591025301) (lf 11274879016) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338079) (lf 972885282054144068) (lf 6510338079) (lf 6510338079)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 6715389545532692463640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094009373) (lf 864790090944610356) (lf 4094009373) (lf 4094009373)) (node (lf 13282160193960349040712) (lf 9076590795872761413646) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 774711505823563816) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926672416805) (lf 7895981168451274506268) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 8456634464) (lf 48933166948361) (lf 48933166948361)) (node (lf 1675403390463148084) (lf 135255768875116) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 47832447000599) (lf 1335392) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416572945) (lf 7822203200455068467230) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610110881943) (lf 11141341222) (lf 122610110881943) (lf 122610110881943)) (lf 3408145)) (node (node (lf 10478164998020038606860) (lf 864786790262095888) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717107957927) (lf 7084333445201925619756) (lf 101717107957927) (lf 101717107957927)) (node (lf 827459) (lf 1108013062084804712) (lf 827459) (lf 827459)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 105561572507664) (lf 417827) (lf 417827)) (node (lf 31339772813337) (lf 864785694911365164) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990819) (lf 135249057988616) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605864921497911300) (lf 94568939094032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 819738703521300504) (lf 57728186064937) (lf 57728186064937)) (node (lf 96718788228421268288241712) (lf 12214403126) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429734148749317144620) (lf 118758262374436) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161191059) (lf 95668451147822) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 7896026204447548293148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 698139315498287116) (lf 5839167571) (lf 5839167571)) (node (lf 17248985325) (lf 8707836089169320017990) (lf 17248985325) (lf 17248985325))) (node (node (lf 7895918115861830975622) (lf 864774695634010128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 963857190132301854) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 747687708499165220) (lf 53332287332377) (lf 53332287332377)) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3178841) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 6198808653873847435288) (lf 125905692598437) (lf 125905692598437)) (node (lf 101717107875993) (lf 810743596881182766) (lf 101717107875993) (lf 101717107875993)) (node (lf 16443613413) (lf 78074720927756) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 734173611149213724) (lf 11476770955) (lf 11476770955)) (node (lf 97318121808009) (lf 117657945423896) (lf 97318121808009) (lf 97318121808009)) (node (lf 614467) (lf 963875880890449984) (lf 614467) (lf 614467)) (node (lf 69826438324271) (lf 134152230699056) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83418980840616371656237060) (lf 954868679756505152) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524477583) (lf 116558702215196) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400518164) (lf 10403037198) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3162371)) (node (node (lf 10330428896601853558792) (lf 85770362912784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93089501971846011145191444) (lf 783718700582027304) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778267) (lf 1098969578946330662) (lf 778267) (lf 778267)) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 711652310450946072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1564851) (lf 954858786970566702) (lf 1564851) (lf 1564851)) (node (lf 16040927463) (lf 91268994875406) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246853) (lf 878301993499017246) (lf 10537246853) (lf 10537246853)) (node (lf 3154485291) (lf 711654511487467548) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 963886876946251860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990771) (lf 127556637229126) (lf 1990771) (lf 1990771))) (node (node (lf 6641530511650192507012) (lf 1597512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365777) (lf 7822176178857304195102) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 891797948303196180) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 972878684850667656) (lf 11274616848) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1098979476296319124) (lf 954855488435683368) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827031) (lf 972886381565771846) (lf 1827031) (lf 1827031)) (lf 3244337))) (node (node (node (lf 10134610055) (lf 3228021) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 774702706307989528) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592287) (lf 98962489540660) (lf 4362592287) (lf 4362592287)) (node (lf 13282160193960348811304) (lf 135249863294996) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10671480967) (lf 13087604776) (lf 10671480967) (lf 10671480967)) (node (lf 90673421238059478307651620) (lf 774704906270769180) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1486246156182241290) (lf 698136016694919176) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16443662517) (lf 140753863966836) (lf 16443662517) (lf 16443662517))) (node (node (lf 84023517546404981246148614) (lf 8456503363) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 95668115193886) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804116164807) (lf 13153894427) (lf 135804116164807) (lf 135804116164807)) (lf 3522833)) (node (node (lf 86321998758028) (lf 11677319184) (lf 86321998758028) (lf 86321998758028)) (node (lf 135802102669479) (lf 95669054717996) (lf 135802102669479) (lf 135802102669479)) (node (lf 843843) (lf 76974940848136) (lf 843843) (lf 843843)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 589840) (lf 1466531) (lf 1466531)) (node (lf 35737953542185) (lf 116559775957036) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852597349) (lf 7969741112153366380552) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 116553870237712) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678565896) (lf 864774698855563288) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806492703664571351088) (lf 117659958689846) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1941739) (lf 96768163708966) (lf 1941739) (lf 1941739))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 61026184060967) (lf 7822284264148849655836) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 747682759690207244) (lf 16309215443) (lf 16309215443)) (lf 1999084)) (node (node (lf 7896026205551422750854) (lf 83571339624464) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16308920467) (lf 10604118046) (lf 16308920467) (lf 16308920467)) (node (lf 119311441764505) (lf 891802896575283236) (lf 119311441764505) (lf 119311441764505)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 6715317487938654404632) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288604825) (lf 819750796135940142) (lf 106115288604825) (lf 106115288604825)) (node (lf 16443547813) (lf 91268860657676) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 819740898585133084) (lf 15944059559947) (lf 15944059559947)) (node (lf 128104447385737) (lf 10201464856) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728707) (lf 105561572769856) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 108863999754296) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 107215269527616) (lf 99516339626131) (lf 99516339626131)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 882790748645785614) (lf 134704470319301) (lf 134704470319301)) (lf 3227907)) (node (node (lf 84122774184073) (lf 810734797835190288) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740197) (lf 810740298346299432) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728667) (lf 891809493645049904) (lf 1728667) (lf 1728667)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 6715371531134182948888) (lf 100616656707719) (lf 100616656707719)) (node (lf 1466523) (lf 95665028595758) (lf 1466523) (lf 1466523)) (node (lf 16577847527) (lf 118756785979406) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 89620801781790) (lf 1171471) (lf 1171471)) (node (lf 11611234443) (lf 756690505747988508) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 14227996756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 127557845188696) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957683957892) (lf 14227767363) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446959) (lf 756691607272882206) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426781003799) (lf 738675561106538518) (lf 65426781003799) (lf 65426781003799)) (lf 3178765)) (node (node (lf 1286299) (lf 819749693805658128) (lf 1286299) (lf 1286299)) (node (lf 31339772698647) (lf 963862687690440744) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348696) (lf 1098987171132375110) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 26940786663433) (lf 783709902878392344) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341879) (lf 963869282746941492) (lf 8523341879) (lf 8523341879)) (node (lf 128108541542568) (lf 96767089967126) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9346855575561) (lf 810742495423397932) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318390292645) (lf 7822203199355556839452) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906414733) (lf 738675560167014408) (lf 15906414733) (lf 15906414733)) (node (lf 1103514964915290292) (lf 7969822192339821985828) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421443301511) (lf 10939777136) (lf 87421443301511) (lf 87421443301511)) (node (lf 106114751766697) (lf 100066161770526) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191327264458147414166) (lf 14496235547) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293461)) (node (node (lf 10551960982613777399830) (lf 954862082686615568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015642742935) (lf 98967589650476) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892581) (lf 6493893499862860808200) (lf 1892581) (lf 1892581)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 155653) (lf 155653)) (node (lf 999886538786652302) (lf 954863182198259728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653869361651925142) (lf 100067101294636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 91268592222216) (lf 1990887) (lf 1990887))) (node (node (lf 22541129293831) (lf 3383707) (lf 22541129293831) (lf 22541129293831)) (node (lf 31339370061861) (lf 95667712540696) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 12080382004) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 140747555733526) (lf 16040960235) (lf 16040960235))) (node (node (lf 1224988445433233416) (lf 94568939651116) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 130304007577765) (lf 783712105525526556) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958111) (lf 891797947497889800) (lf 1958111) (lf 1958111)) (node (lf 135805189939383) (lf 9002983982254581809200) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 1597566) (lf 118209782161559) (lf 118209782161559)) (node (lf 105564995961000) (lf 10603790366) (lf 105564995961000) (lf 105564995961000)) (node (lf 1777753) (lf 16375832692) (lf 1777753) (lf 1777753)) (lf 3522841))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 117655261069328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11511025036863824265240) (lf 94565516967980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549))) (node (node (lf 756688309476966532) (lf 1335312) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716705222823) (lf 10201137176) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115624272048) (lf 12214730806) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676909) (lf 127554489745446) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190542357) (lf 98963563241524) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 954848888547246108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (lf 115457138711704186097745982)) (node (node (lf 31337759301641) (lf 810733698323546128) (lf 31337759301641) (lf 31337759301641)) (node (lf 29140480991253) (lf 7822194198753371848744) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564376728) (lf 792724804284579878) (lf 14564376728) (lf 14564376728)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 702645112269930520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516157) (lf 105564793733166) (lf 516157) (lf 516157)) (node (lf 7047274567) (lf 135249326424076) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 10940022812) (lf 24740957921293) (lf 24740957921293)) (node (lf 6789194545579406164104) (lf 6420178592157042720796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14295801989) (lf 14227767368) (lf 14295801989) (lf 14295801989)) (node (lf 62129856913457) (lf 135252279214136) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190661) (lf 105564056043584) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715651750) (lf 10469900316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771093) (lf 1071941932995690510) (lf 134704738771093) (lf 134704738771093)) (lf 3326211)) (node (node (lf 119309428007063) (lf 10603446288) (lf 119309428007063) (lf 119309428007063)) (node (lf 134702322573461) (lf 105564391079976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826911) (lf 1044936279022436408) (lf 1826911) (lf 1826911)) (lf 3506477))) (node (node (node (lf 2617434119) (lf 3162479) (lf 2617434119) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 756688307798474776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575901) (lf 11677974574) (lf 4362575901) (lf 4362575901)) (node (lf 1908841) (lf 7969786151448175050766) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 89620801896478) (lf 25840603750407) (lf 25840603750407)) (node (lf 1417261) (lf 6715389547731715719196) (lf 1417261) (lf 1417261)) (node (lf 48933166964745) (lf 117656200806486) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007157) (lf 140751984918616) (lf 2007157) (lf 2007157))) (node (node (lf 17044108140551) (lf 10939662432) (lf 17044108140551) (lf 17044108140551)) (node (lf 35737416605713) (lf 774706004842872862) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441748167) (lf 1071941933532561430) (lf 119311441748167) (lf 119311441748167)) (lf 3211535)) (node (node (lf 10478020865789331144716) (lf 11543085072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 65424633159703) (lf 92367433367592) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 1062977065811017832) (lf 843877) (lf 843877)) (lf 3178809)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 105557948629008) (lf 303139) (lf 303139)) (node (lf 1515577) (lf 864785692898099244) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315))) (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999397) (lf 810731504266543128) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819226783) (lf 864791190456238134) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 94568939765804) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907620) (lf 98966515908636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040648847) (lf 1098963530357309448) (lf 16040648847) (lf 16040648847)) (node (lf 1112522164304265398) (lf 8560262135479863541828) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532423) (lf 783709901133381648) (lf 118208171532423) (lf 118208171532423)) (node (lf 3557187603) (lf 963857188119035934) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348761) (lf 17180917787) (lf 53332287348761) (lf 53332287348761)) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 8456634384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 101717107974297) (lf 94566456623148) (lf 101717107974297) (lf 101717107974297)) (node (lf 16443580645) (lf 8560262102494514708488) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 107212585041944) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 954846692342661144) (lf 128105521160359) (lf 128105521160359)) (node (lf 140750441873584) (lf 954868680561950784) (lf 140750441873584) (lf 140750441873584)) (node (lf 62129856929839) (lf 118759067680816) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524510351) (lf 7896161312436369653788) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762089264516544363790356) (lf 1098963530625744908) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70927023611969)) (node (node (lf 48929945329673) (lf 954848888546885648) (lf 48929945329673) (lf 48929945329673)) (node (lf 64325255864341) (lf 94569274638376) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 1044926383417786406) (lf 1007709) (lf 1007709)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 711652308840333336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1007679) (lf 7896161322331974303790) (lf 1007679) (lf 1007679)) (node (lf 7449927719) (lf 6493929531958414721038) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 85770363232284) (lf 95118293049483) (lf 95118293049483)) (node (lf 8560118009301034123400) (lf 711654509474201628) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736550504451858498) (lf 8456634440) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13577380161132323242032) (lf 127556503011396) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117108525670533) (lf 117660831105096) (lf 117108525670533) (lf 117108525670533)) (node (lf 8781505959233624260750) (lf 6715371534432717832222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070630109332) (lf 747682760227078164) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3514795)) (node (node (lf 119309428007049) (lf 92363808899088) (lf 119309428007049) (lf 119309428007049)) (node (lf 134702322458773) (lf 7896161319033439420456) (lf 134702322458773) (lf 134702322458773)) (node (lf 8523604055) (lf 1044942876092203076) (lf 8523604055) (lf 8523604055)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 7084324427007554584600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040680) (lf 96766955749396) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480971) (lf 819747494782369827) (lf 10671480971) (lf 10671480971)) (node (lf 59926672416781) (lf 774704904257503260) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 1032288) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724904574675183108148) (lf 135255903092846) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 30238650327059) (lf 786499) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446953) (lf 7895990176750040891422) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 11812429872) (lf 135804250415303) (lf 135804250415303)) (lf 3440913)) (node (node (lf 85837127663780156267462668) (lf 95662343831568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107957911) (lf 7895990184446622285868) (lf 101717107957911) (lf 101717107957911)) (node (lf 827427) (lf 1099009161364930670) (lf 827427) (lf 827427)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 116553870278672) (lf 1351843) (lf 1351843)) (node (lf 35737953558569) (lf 11543314476) (lf 35737953558569) (lf 35737953558569)) (node (lf 1597603) (lf 140746616209416) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605869319544422404) (lf 105564055535632) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 864774696171208728) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806492703664705601592) (lf 116560447045686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639371844329750572) (lf 127554355527716) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 12013723795) (lf 95665028186147) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 819740900531290140) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 698140415009931276) (lf 14430150867) (lf 14430150867)) (node (lf 17181868268) (lf 8707908156658962727000) (lf 17181868268) (lf 17181868268))) (node (node (lf 7896026205551489900690) (lf 954846689523597328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16308936883) (lf 86868935573534) (lf 16308936883) (lf 16308936883)) (node (lf 48933972287513) (lf 792723704772952100) (lf 48933972287513) (lf 48933972287513)) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3211609) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 6346382606463792283672) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115288703145) (lf 810743597954924590) (lf 106115288703145) (lf 106115288703145)) (node (lf 15906676933) (lf 7969633027961332547596) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 711654507528044572) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289445) (lf 83570400690200) (lf 128104984289445) (lf 128104984289445)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 69826438291503) (lf 135251742343216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321931657363) (lf 105564055797824) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221927) (lf 954848891365916700) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311307530437) (lf 738675560569667598) (lf 119311307530437) (lf 119311307530437)) (lf 3187075)) (node (node (lf 10330573028832560988180) (lf 756691601501437968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93091568025198314593337380) (lf 783718701655769128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608356753915930) (lf 1153012774474874918) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 86871619387416) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564843) (lf 963865985285799982) (lf 1564843) (lf 1564843)) (node (lf 16577798375) (lf 96766553096206) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 107212987498526) (lf 11610988677) (lf 11610988677)) (node (lf 3020251147) (lf 6715371533333206204444) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504384708614) (lf 116555749523540) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986913395) (lf 129755660517446) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822122132367603810436) (lf 13087260744) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695688749) (lf 756691605259616286) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426915254343) (lf 1044920335634071572) (lf 65426915254343) (lf 65426915254343)) (lf 3227913)) (node (node (lf 972878684850651272) (lf 92367432777744) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1098977826827436180) (lf 963862685677174824) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111)) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 94568200896536) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523358271) (lf 12080185396) (lf 8523358271) (lf 8523358271)) (node (lf 13282160193960214593576) (lf 140747421515796) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11745222791) (lf 107213659029544) (lf 11745222791) (lf 11745222791)) (node (lf 90673421184014633310388236) (lf 6715398554930970476572) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1941701) (lf 698139315229851656) (lf 1941701) (lf 1941701)) (node (lf 16443547861) (lf 140753998184566) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421443301523) (lf 1335408) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318524526761) (lf 810734800788160542) (lf 97318524526761) (lf 97318524526761)) (node (lf 118211661586583) (lf 13154607172) (lf 118211661586583) (lf 118211661586583)) (lf 3178773)) (node (node (lf 1302559) (lf 95665967710224) (lf 1302559) (lf 1302559)) (node (lf 100617327796375) (lf 7084360466799689891884) (lf 100617327796375) (lf 100617327796375)) (node (lf 876611) (lf 7969624018563054534664) (lf 876611) (lf 876611)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 8456306704) (lf 1351717) (lf 1351717)) (node (lf 35737953542169) (lf 954857687458938924) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047258181) (lf 6789194527430081380360) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 10939531280) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691389105) (lf 963870384271835190) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906726061) (lf 101166210285606) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944596496403) (lf 13087653934) (lf 15944596496403) (lf 15944596496403)) (node (lf 61026184060943) (lf 864776896805077020) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 792718755963994124) (lf 14430134419) (lf 14430134419)) (lf 70927023792239)) (node (node (lf 1253401) (lf 711654505045000208) (lf 1253401) (lf 1253401)) (node (lf 8929043885775664726162) (lf 10604232734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564376788) (lf 972867689868099620) (lf 14564376788) (lf 14564376788)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 7084252369413516525592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 864792845495992472) (lf 100067235512366) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15369543845) (lf 96766418878476) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740152582155) (lf 107212853280796) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716705222793) (lf 83571340345368) (lf 101716705222793) (lf 101716705222793)) (node (lf 1613893) (lf 12885819456) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 118759604551736) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 12885426211) (lf 117108525670547) (lf 117108525670547)) (node (lf 131403384971407) (lf 963856090620674076) (lf 131403384971407) (lf 131403384971407)) (node (lf 117112149942421) (lf 891797947900542990) (lf 117112149942421) (lf 117112149942421)) (lf 3260675)) (node (node (lf 101715094462613) (lf 864777994168942608) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973740181) (lf 7896026211044618059816) (lf 101716973740181) (lf 101716973740181)) (node (lf 14899888282) (lf 1044931880975925296) (lf 14899888282) (lf 14899888282)) (lf 3375405))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 127004935774343) (lf 756688305114120216) (lf 127004935774343) (lf 127004935774343)) (node (lf 1400987) (lf 11677728814) (lf 1400987) (lf 1400987)) (node (lf 16040911047) (lf 130851414065166) (lf 16040911047) (lf 16040911047))) (node (node (lf 17043571204107) (lf 107212987826206) (lf 17043571204107) (lf 17043571204107)) (node (lf 15772000427) (lf 756690506821730332) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 116556689178708) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443662515) (lf 129756868477016) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309060) (lf 14228676692) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688721) (lf 6420241643651337650206) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426780905495) (lf 792718756635082774) (lf 65426780905495) (lf 65426780905495)) (lf 3195149)) (node (node (lf 1302683) (lf 864785690750451728) (lf 1302683) (lf 1302683)) (node (lf 65424767508503) (lf 92366493712424) (lf 65424767508503) (lf 65424767508503)) (node (lf 12987084341976450695256) (lf 1107994370387132486) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3473717))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 7822203197156533583896) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 963869283820683316) (lf 4228243487) (lf 4228243487)) (node (lf 128108541542568) (lf 101165136543766) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 26939175854093) (lf 864785697394393132) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390292621) (lf 7895990175650529263644) (lf 97318390292621) (lf 97318390292621)) (node (lf 15839297676) (lf 747682759421771784) (lf 15839297676) (lf 15839297676)) (node (lf 2023543) (lf 8560262117887677497380) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 8456634435) (lf 100615985504407) (lf 100615985504407)) (node (lf 864788446912544936) (lf 7822284265248361283614) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798002144061571222) (lf 14496784472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 10551960982613777399822) (lf 98963563118608) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 135802505322663) (lf 810742499382820908) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925349) (lf 7969633025762309292040) (lf 1925349) (lf 1925349)) (lf 3522881))))) (node (node (node (node (node (lf 286727) (lf 3260741) (lf 286727) (lf 286727)) (node (lf 999903581552459926) (lf 100063074762768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9076626847213796245654) (lf 819749698637578284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892547) (lf 96766150443016) (lf 1892547) (lf 1892547))) (node (node (lf 40133315338247) (lf 3408255) (lf 40133315338247) (lf 40133315338247)) (node (lf 26940786647049) (lf 810731500642664472) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575583) (lf 98964503003188) (lf 12953575583) (lf 12953575583)) (node (lf 15906726059) (lf 7969786155846221561878) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225005488064806924) (lf 11543085091) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 130304007577741) (lf 7084360458003596869660) (lf 130304007577741) (lf 130304007577741)) (node (lf 1826959) (lf 1044920334828765192) (lf 1826959) (lf 1826959)) (node (lf 135805928259798) (lf 9445705840024416354352) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488019) (lf 702645106632753168) (lf 100615985488019) (lf 100615985488019)) (node (lf 105564995944616) (lf 86869874901022) (lf 105564995944616) (lf 105564995944616)) (node (lf 53332287348821) (lf 16509747227) (lf 53332287348821) (lf 53332287348821)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 14362001424) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11511056563710617518104) (lf 11543511084) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7852564517) (lf 8560172030501967134728) (lf 7852564517) (lf 7852564517))) (node (node (lf 92369178402950) (lf 1597456) (lf 92369178402950) (lf 92369178402950)) (node (lf 97318121824393) (lf 954846690329395224) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620231119024) (lf 12214845494) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1941677) (lf 135251071254566) (lf 1941677) (lf 1941677))) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943850287122169870) (lf 85769423749148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133)) (lf 2105473)) (node (node (lf 48929945346057) (lf 819740897712504848) (lf 48929945346057) (lf 48929945346057)) (node (lf 64324987412517) (lf 7895981175048344272936) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564360344) (lf 828753601303609382) (lf 14564360344) (lf 14564360344)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 499755) (lf 864786794422992942) (lf 499755) (lf 499755)) (node (lf 7047274535) (lf 140746884644876) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888517) (lf 10469531676) (lf 24740957888517) (lf 24740957888517)) (node (lf 8560118009301034123428) (lf 7084261378811794538524) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15369543813) (lf 14362001480) (lf 15369543813) (lf 15369543813)) (node (lf 70926084186217) (lf 140749837434936) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108257235077) (lf 105561572532288) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781442908838841073806) (lf 85770363600924) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470204565) (lf 698140415546802196) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 101715094446217) (lf 86869874556944) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 954855485617012776) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338135) (lf 1071957876786708536) (lf 6510338135) (lf 6510338135)) (lf 3359023))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707362447522) (lf 92369177608216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4094074925) (lf 100067638165556) (lf 4094074925) (lf 4094074925)) (node (lf 62129454243881) (lf 8560081961807954444302) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81604190059559036492267526) (lf 86869874860062) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055131661) (lf 7084324429206577840156) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259986953) (lf 14362329174) (lf 57729259986953) (lf 57729259986953)) (node (lf 64329148440629) (lf 130857453863016) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 30238650343447) (lf 13087146080) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446957) (lf 94568603549726) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 1098963531296833558) (lf 119311441748119) (lf 119311441748119)) (lf 3244303)) (node (node (lf 10478164980977407000588) (lf 94566456066064) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 93694038668630720082395158) (lf 11275321384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876645) (lf 1071984265065775208) (lf 876645) (lf 876645)) (lf 3211577)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 105560632983568) (lf 319523) (lf 319523)) (node (lf 35737953558581) (lf 864785693971841068) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925283) (lf 118756383326216) (lf 1925283) (lf 1925283))) (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 819738701508034584) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 105565330604086) (lf 1581121) (lf 1581121)) (node (lf 1639371844329750628) (lf 101166076067876) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10134659219) (lf 107213927465004) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907596) (lf 7084369465202851627036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130856783495310) (lf 1107970729612066824) (lf 130856783495310) (lf 130856783495310)) (node (lf 135805122822326) (lf 8781623064364780814404) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118209782210711) (lf 810731499300257808) (lf 118209782210711) (lf 118209782210711)) (node (lf 7717953587) (lf 963857189192777758) (lf 7717953587) (lf 7717953587)) (node (lf 48934106505241) (lf 17181139072) (lf 48934106505241) (lf 48934106505241)) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 1032208) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288719529) (lf 11543756844) (lf 106115288719529) (lf 106115288719529)) (node (lf 15638241477) (lf 8707836055084459556872) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 10201096216) (lf 5033271307) (lf 5033271307)) (node (lf 128104447402121) (lf 963853889584152600) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 62129856897071) (lf 127555160834096) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 83418980840616371656237074) (lf 107214598553654) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221931) (lf 954848889352650780) (lf 131403519221931) (lf 131403519221931)) (node (lf 102762974726248130400632852) (lf 1107970729880502284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926084087873)) (node (node (lf 48932092846101) (lf 85769423388688) (lf 48932092846101) (lf 48932092846101)) (node (lf 64325524299813) (lf 783718698971414568) (lf 64325524299813) (lf 64325524299813)) (node (lf 761883) (lf 1062940781927301158) (lf 761883) (lf 761883)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 7822131139562495524888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 417835) (lf 954858784957300782) (lf 417835) (lf 417835)) (node (lf 7986798663) (lf 6789077437138304417806) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246859) (lf 878294296917508126) (lf 10537246859) (lf 10537246859)) (node (lf 8560118009301034107016) (lf 711654510547943452) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027664485213765386246) (lf 1032264) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13577380161132323209264) (lf 135253084520516) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 117110136348821) (lf 13087146056) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 7084306415907579953182) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 792718756500865044) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3547567)) (node (node (lf 828746454143238280) (lf 954855485616750608) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828761849185206420) (lf 954855486422417448) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6376054815) (lf 1062957274601717828) (lf 6376054815) (lf 6376054815)) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 7822194189957278826520) (lf 1384489) (lf 1384489)) (node (lf 4362592311) (lf 864790092957876276) (lf 4362592311) (lf 4362592311)) (node (lf 108807456308923179341512744) (lf 101165002326036) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222795) (lf 92369916067880) (lf 11745222795) (lf 11745222795)) (node (lf 59926403915789) (lf 774704905331245084) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 1032304) (lf 57730333745161) (lf 57730333745161)) (node (lf 1675403389523623988) (lf 140753461313646) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 47830836371475) (lf 1597536) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695639569) (lf 783713203023888414) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 11812167728) (lf 119311441649815) (lf 119311441649815)) (lf 3457297)) (node (node (lf 10537353364) (lf 954858784151683088) (lf 10537353364) (lf 10537353364)) (node (lf 105015777091751) (lf 783720899605282860) (lf 105015777091751) (lf 105015777091751)) (node (lf 876647) (lf 1153052356893474926) (lf 876647) (lf 876647)) (lf 3473723)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 6443040784) (lf 1368227) (lf 1368227)) (node (lf 35737953558553) (lf 7896161321232462676012) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 7969732104954111623176) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209030) (lf 10939334672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 7822284261949826400280) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806492703664705601584) (lf 963870382258569270) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1639370194860933164) (lf 135250937036836) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161207443) (lf 95668451278894) (lf 14161207443) (lf 14161207443)) (node (lf 61026184060971) (lf 100066027552796) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309199059) (lf 10403020812) (lf 16309199059) (lf 16309199059)) (node (lf 2097396) (lf 8781695132953935151192) (lf 2097396) (lf 2097396))) (node (node (lf 7896026202252887867526) (lf 83570400100368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 10603986974) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 828752501791981604) (lf 53332287234073) (lf 53332287234073)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 6420169582758764707864) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115288703129) (lf 98967723868206) (lf 106115288703129) (lf 106115288703129)) (node (lf 15906676901) (lf 81373255860236) (lf 15906676901) (lf 15906676901))) (node (node (lf 765696608578928779) (lf 756694358065217564) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 101716168319113) (lf 10201333784) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 105560633245760) (lf 1614019) (lf 1614019)) (node (lf 13503521126143666995246) (lf 140749300564016) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190675) (lf 107215269396544) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 963856088607408156) (lf 105015240155279) (lf 105015240155279)) (node (lf 134704738771155) (lf 747682759824424974) (lf 134704738771155) (lf 134704738771155)) (lf 3195139)) (node (node (lf 10330573028832560988168) (lf 774706000279355408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93091568025198314593337364) (lf 783718702595293224) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827027) (lf 828759098861748272) (lf 1827027) (lf 1827027)) (lf 3424553))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 96218610196615) (lf 711652312464211992) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 15638257863) (lf 101164599672846) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611119757) (lf 89620801650718) (lf 11611119757) (lf 11611119757)) (node (lf 90068884478223274941366282) (lf 7084306414808068325404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503909063) (lf 14227865684) (lf 15503909063) (lf 15503909063)) (node (lf 7852679219) (lf 130855172161606) (lf 7852679219) (lf 7852679219))) (node (node (lf 7822230220957885309074) (lf 963886881576763476) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189333009) (lf 756691606333358110) (lf 26941189333009) (lf 26941189333009)) (node (lf 48934106488855) (lf 1071941933398343700) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 237595) (lf 783720896249823248) (lf 237595) (lf 237595)) (node (lf 1098979476296204436) (lf 963862686750916648) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1826975) (lf 1062958374113345606) (lf 1826975) (lf 1826975)) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 774702707247513624) (lf 57727112241189) (lf 57727112241189)) (node (lf 4228309039) (lf 954862083492184116) (lf 4228309039) (lf 4228309039)) (node (lf 15638249700) (lf 9445705824631253565460) (lf 15638249700) (lf 15638249700))) (node (node (lf 11745353871) (lf 783720904101576748) (lf 11745353871) (lf 11745353871)) (node (lf 90673421238059478307651596) (lf 7084333436405832597532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1613965) (lf 698140414741495816) (lf 1613965) (lf 1613965)) (node (lf 16443547829) (lf 7969786163542802956324) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834835) (lf 917571) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783085) (lf 98966650126366) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804653068487) (lf 13154345028) (lf 135804653068487) (lf 135804653068487)) (lf 3195157)) (node (node (lf 10551816850382935736334) (lf 864790088797028368) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 135801968418983) (lf 810742497369554988) (lf 135801968418983) (lf 135801968418983)) (node (lf 942147) (lf 5534662808028219293704) (lf 942147) (lf 942147)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 116555749425168) (lf 29140078370853) (lf 29140078370853)) (node (lf 31339638497305) (lf 963864885774172204) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258149) (lf 7969786148149640167432) (lf 7047258149) (lf 7047258149))) (node (node (lf 756688309476966532) (lf 6442999824) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716168335525) (lf 864774699795087384) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744825) (lf 100063075106870) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906726061) (lf 107763280150566) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004465171) (lf 95668451393582) (lf 29139004465171) (lf 29139004465171)) (node (lf 61027123585063) (lf 864776897878818844) (lf 61027123585063) (lf 61027123585063)) (node (lf 8929188018558074372242) (lf 828747552983023628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 115457138711704186634747998)) (node (node (lf 13745439023113) (lf 756690501989793808) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 6420241649148895789096) (lf 1482805) (lf 1482805)) (node (lf 119311374647448) (lf 1044925283906158628) (lf 119311374647448) (lf 119311374647448)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 702645109585575960) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 833265998702641304) (lf 864786790799114286) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 954870333855924252) (lf 24740957888523) (lf 24740957888523)) (node (lf 128105521225897) (lf 10201579544) (lf 128105521225897) (lf 128105521225897)) (node (lf 11953940559313576148996) (lf 105561572900928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407344877742) (lf 127555697705016) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86321931657349) (lf 12886237248) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403384938639) (lf 85769423945756) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 972862741193359374) (lf 134704470319253) (lf 134704470319253)) (lf 3285391)) (node (node (lf 119307280507029) (lf 86866250678288) (lf 119307280507029) (lf 119307280507029)) (node (lf 134702591025331) (lf 819747497601056808) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321749) (lf 1062946279485440048) (lf 6510321749) (lf 6510321749)) (lf 3391789))) (node (node (node (lf 1543626759) (lf 3178861) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 7822176175558769311768) (lf 100617059360903) (lf 100617059360903)) (node (lf 104465551409306) (lf 95665968119854) (lf 104465551409306) (lf 104465551409306)) (node (lf 16040911015) (lf 135249460641806) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204103) (lf 10940039198) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745452171) (lf 92369446043676) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 14228111444) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880243) (lf 130856380121176) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 7084324430306089467934) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 882790749182656534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 1269907) (lf 94562832187408) (lf 1269907) (lf 1269907)) (node (lf 30239992635415) (lf 11275075624) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585337444088922204) (lf 1153030366660919366) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 7895990173451506008088) (lf 31338833174537) (lf 31338833174537)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 15638249640) (lf 108861718052886) (lf 15638249640) (lf 15638249640))) (node (node (lf 26939175854089) (lf 107213927022636) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577771) (lf 783712103512260636) (lf 130304007577771) (lf 130304007577771)) (node (lf 1827015) (lf 792718755695558664) (lf 1827015) (lf 1827015)) (node (lf 69826975260759) (lf 6789194543922755797030) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171548823) (lf 13087260784) (lf 118208171548823) (lf 118208171548823)) (node (lf 864788446912544936) (lf 864777996316704798) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076770979996205891734) (lf 15570526312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211543)) (node (node (lf 105014031999119) (lf 12080021520) (lf 105014031999119) (lf 105014031999119)) (node (lf 135801968320663) (lf 7084369473998944649260) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 82472499068936) (lf 1876163) (lf 1876163)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p29088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c79881fa9eef01f47bb41998c5e19da0cac1990032065280ed01d203e3a541458ebea03f0a3c14b8e8ea03b3844704828d1c05406e10a80490479406623985cb1d21405e087815283e3033c0f847c390de1f0a80ac6450ce1404e1698326a02318f4122500f8a7a16f2806c0b101b103b60768026a017122420050098c26009a803c10f032540162fd85fd0d7d3cfe19387111e7d400e3fa885c8453083401a82ef0451400608781589fff053c1e94ffd816203e2387c5d30b791c2e38586050e1d3d660ee8f590b793fee09e849a84db085c330826c8f0712143c142078bae081a3f9c88f08a21ffc3f94ff987d222243f1c87b0fc5082624682089fef121435f487190fe21c21dec3bd02a50b6e10c82db004d3f5602e8fd49feb3cb421d81529fe7121425247358ea21cd440684d09fe31944268c4b109a13fbe258806909a521d643388749fdb0e4422f4feb88ba0c2a7f4c04f02a93f9e10b865f0c2d3f961288fe39e861d427f0c1170ace147a7efc0930f431e847eec87f0ea5215e42b87d390f21f4a7edc66f1fb3093c7ebcf4310a51f3e43e87ce9fab12c426880931fa7203443e87509fa30b641a1482590f620927e7c4b71f9b01142644fcb8ca619e27e4c20d1ee208b27e3c465092912fe25784be9f8b21f44064fc39f863f1475282711d293f16144827d1d153f0e7468eaf04ee3a6a7e0c20d04513efe03680a09f7b194c33b4fbb842e197c30b801d04d53ee63af87a29f6f1b6c2de4fb58752187c01c822a9f67187427486709f6310943d5887d0fc93ebe16c80b501f13eb637c87169f3f043c0aa4f4b89163d2a748ce910bb93aae0ec847902ce07ea750c5df1d23125c73cc84910961fea72cc1dd040d1e0e16c83770691057638b87190db218cc30b415782ae00440ae40a9842a010c31d83c9056e090a053c0a9001a029a39cc06d014d1cde00587390e6d1cfe2ef8725084f3cbc42043ff86ee12921fdc845010f21ec3c14085842e0fc4156826a80131b143208672800f016402d805d00ae021c04180850202002473c8e591cfe3aac750805506663e9c769821707fe18fc39f826507e20fec1fa8ebb1af2001c00083850702123c172842708be1f9c17d87391d221e843f4c61f04511cfe02a8fa71da6001c000829d054a3a4475d861f0e7d0ffe02a8fa71da6085c00380011f3e09a41368ebb053a0ffc7488ed90c3e190c39fc67110aa216439c873f0f421fa4114842705ca123c1c14e7980b2015c73c85031c953e7e10b8fac9f1f12e47c74e798106021c02d80571cf23e7c25c80550cc63dec26d8185154939e600480850106021c02d80571cf23e7a7d6c2a507e209aa73cc663042e12e402a84db1f5a39e41354fad84aa324a3bdc5450b411d0e3a1877a9f5715b426d4fa98a7616f27d3c2170cb20aa41344fa58732117a7d1c4b90cae136a7d0c39108053b5e02781589dab3e443f34e9f821e065a73cc18514b915d643387e88013040402c805b00ae01541ec80090aea392c73c8e7b06663dea004c3d902020214043805b00ba015c02a8007000239647558ea10666085c13682650c7e197c32c829d1dae3b4c748861f001219c474f88550e721e8411482ef09ea3b522bac05b00ae15d47cfc5031ca515d602a86630972015c26d85d30aea140c69985bc9f3b12dc2644f9b896e085402880269f333e4c338477790fe1dda432c87d10c93e5e27f85750b793e566a285bc9f273e4442a4809907e20227c8c87f0f413e3e2b784da8f53044422f47478e8e1ea205bc1e1016d3e36198832b08bd20de43388369f1708c40134f7f8a0614041a4474f8f3a177c3a7884c8f273dfc3c94f898d520d227c3c8410bbd3a7e7648f7b1d3d3e1610b826c9f0704540c84f81821e06427bfc88510813df60a6813d004d051e09c8147004d08262eb81dd01ee08227bdc2170cc609b2402c8050ebf21e43af40098c8200223bcc8670ef1218e43c88629ef321fc4014f778cc609aa414c885105120be3b888428f7f22043df482d909620ba3a4c74910593dd60ed81f09ee70de42534f71901220fc3d340098012000430e84bf0ce23dbe401887f10a93db61bc8f6890d721ac3664f6b85b20d12352c6550ced1a0616c86a504660c3233fc67f0bf61a02441c65b0e1121ae441888510d521b60448e068e971d2c4364f69887612927b3c43709493d962058f6388b20d327b0c2190436117a7afc2d9061d3d76353871a9eb709dc74b47898ff21dc644087888e9b1d343b84f59822e081a7abc7f90fb322043ec4899897616f244bc899112e009a7aac5130ac53d4e1dd8f4e9ea30e447a7c2d908bd3d360a0849a9e9707740be82069e930afc1c24f478c7213227a2c79f1e8721f43d54f418172041a3fec74f0ff9213e39a884f0bf13cfe392888b0f9721bc3e547c7910a1f1a79ec10f004d3cee0ee82089e7314542a64f3783b20dc4239849703fa3cd63fb8f33910a1e4a798c88d0f37212c3cd4f2f910a220a796c43509493cae24b8f29910622143fb4f2783b6035c0f84f2588e211940eb8351092e03143fd81eb1e471d343c74f2183ae03140f581070ed71e24440876a83df076c0a181ee8937076c0f744998936111424c4f1f83ae170423281e88bc707642e5847303f517862f185a90bc13c7620b846f09313c6e345845d0b79) (ReplayFast.packedGroup 6 0x409a442c4e7205d220613f8fe490ff11ac790487d8c8e3f6a004c6470011196e32d90bc90f7192c829486f80d2411a434c4e32145214602b90a89097194c43448498d8641e241fc05b20a917b603285ec907b18ac82c483b896e40da41cc06920d9207e2589030903b01a484747e9841a1fa20f4c1d703d107de0ec81f683fb07640fe4227841a089a116c20d0459089610682248457083411541eb83ae07aa0f6c1d703d907960eb81e483cf075c0f344c3895e130a0fdc1d903f507e60ec81f884a7083c129424b841e092a269c4b109a5093e107824e849b083c12647218e221c82391c7110e451c7e388871e8d030dd434044d589621352392c7110e491ffe27490348f3b1ffc3ce47918ffe1e423c2c7ff0f091dce3ff87728feb212c42447458fea1d123acc7f50eb11fb641f87ec8e8320fc3a04813907e204a3b0c83f0ec1205e43788168f7321bc3dc476f90de1dba3edc87b0fb51ede43d87b69033220440c473d91021cf240dc88510351d7643f875c8fdf21f43f7473390fa1cca2fcc8510bf116d641e85b4903720e42da4819907616d2279c81f09e51fc640d84f28fdf206427947ed903a13ca228c7f108a11eee3f784508e7b1fb422842d78f760b5a005c73d00151cee39d800a8e671ccc00547418e82002a3a2c745001541a60319068a0af01a482b5011842a4042114c62304513f8625d8fe09fe301a47f84fb5851a3ed21ffc48507fd3e3e03d8f8e8233077c08c42e384320b8a134c21704d1099e10b826683e7076c0f94245842a0912121c215048508fe10a823e848308541204265842e099226dc4b909b50e7610d839c8a3f12ec28f423d842a08f2102c1dd0409082e0ee820a84070774101408580f20212833c21920cd41c603a90709ef701f47bd50dd88b2115420144cd8c8a12c481f84cc8e730a9c39c50db82ea009a865c4e9219543661558f7684a3191c1078fd704a1435e0378217054e0ccc13450d58d8219aa869c0ad01d140d601d9034a1a3054c00f80d89fb709f47ed4f5189123d423c7c78f08a2212c3f850cf873e05623dac7f50f6941f6140907c9fb30fac22f400984fa083c004831b1fb1433632d87069fb7083c18d86c51fb5432e01d8fb31ede40d2433c28110cd3f5e7eb8670a07b40f433750c98e6e203a863c21707e61984133426b842e09ac13490c587d63e32830c21720c1430e42188239102208a860c39f026140d6257861d206942fe1528f76a143016c33890a1216142b625890ac822f3edc2de81170a3d42f68218706898312bc26050bb8c3619c285cc20f04a141f6107864720f9419e3439066a0a7083c834832120a542de3228734a16b03ec04950b38c8a13427bbc2171eed42c601681ad012942be0778026a15b155c269503b841e40ea855c5410b4d3dde1f88f76a153191c82a50a78c3a1904362866ea14b040404950a38c36405204bc6d90c72025a830c66120c1400e3ac90030cdd42868018758a13f200c04a509d821a068c0b95097838e425a2bbcfe3011d15ce2bb8572a0e701ec83945398a7216f2285c50b0b7921a6160867a8d73083c32683210d06094443486b88e7f172439f509b8b222aaa430c87f10c11d8e43e8762a0f30bb431090788f571eac1b950998392425e02080a4a12b15042d148698f6a1fd443444c98c5e150c26447eb910a1fac2285055841e09ec82a509381ae0552848c6d90e0d411e2ab9046899f1d643fa88150962133a823c4b104fe1944823908f87b6415a846c1c900820282406c80d10fa20cc2cc508b842e3dda844c1bb0149421e2a285a6a08f411c269508589a22046074876710211f3e32a86788f571f3c3d54fcd8ca201a47e6508389061292840c659055e026283fc03b0a4a0434260817310021df643e877c8bdb17b42f2907d87b6094283dc05d20a3414404a50798d061a4a83bc3cb02ad081e1038ffca0eb04340b950738cae3e3a838c3331f4d41be3038609004d41b625883e52062415c823d047102515ce2b985bc9f5712e432a8faaa0d7192c35b50698c961342833c32d05fe02d4171506580ba13421fec3f707fa117a831c21704d50266317867c812f151c1e586fa8003025c0008098a0c30fcc135505f895e00c42604e9f837a3a7a264c4b709913f76170845e90073f74401505d806240e2264c04f0991416e32c9059855219e282bc20f0ca20942042c65901093f9610781a507b63f9404b50558632093a829c813208e093a828c7590fea20547f8464f8962193c2aa84d2a09f0734826c2bd014d412e42d867090bb21743da486787b60eb47d88866a093003400e86390a82132217ec2fd08bd3f367e687b4a08f20fc3d950458cb6220c821c60b0d7d410630c86708acf15ac2b385bca07f19c481ecfc510a540ee18d824ea07312bc312852309813f363fa881509a1160625c8fcc8aff15fc2db8580a06f1b6431c8616a06b14942604fcf8c7215047e74f47896e3d1a819c3e510cd21763fa885d0cd940c6327855d09a50ef6023801f01660ef422f502fa02a0174816c85b205702543abc83f0ead102603680a4880f101c2298408a05318b433e4fb5841a3ed2433c20f10cd409e0cb8011014121e63d7876790f21d9a812c011001a0642811c00d0325219e323806504a11e06433878082a308d40a883d6a043076438885c90902)) (q (ReplayFast.packedGroup 6 0x1aa406d850ea4a3174c287524f8dfa057c810524d88d603140f5524b8b92172c5c15249890e1cc2923c5130b1214ba922c63b04890d2e2e984d90a1d0d1e1a58455068d490e3468718a48309542034c9398ea103c649523f8286152a91ec255247743741a252399eea48de27c8718a46b0d24152834ca467198413341198a3a04627b6c4851ed948c61bc84a4a45f10dc254522d80ea0992915c6b1245312042e88724a44f051401352258c6e0902821c6052085488e12b825f087d3e061f880791f013e2606d8f88a4431f3419343b388ce0e2c208821f07661f0417c521f8c6e08fa3e6c79b0f99487611f921b8c7618dc38d521986f212aa90bc2d306aa0bda3e0c7db0f81484e3df87d92425485608d852ca4270bdc22783b6a423097c805520f8e8217e2906c4750e45441624191048ac720b42b1520b885e1292904c6590ced481e3588724a40b18d47ce52038dfa057c203520184b610028ffc7e30f2d47f632f8266a3f73cbc39248278a3204623c8c791104d47e621d809b03a50c1e7ba83070e3147de11791f70e260c328fbc22f07a147d61bb91e0a3e714542bd51f182920f4a8f7c075004d21ae358886aa3db0adc8ee486b90d61c928f5c4810e463cc40fe51e99f6e1bea8f3c70119c5479609181e8a3c7053c24d51e1890a12aa29bc5370b79477e380872283db04b40f651dd80860292416c82d1119476e31d823ea3b3120c21484a4a3af013411e51d582be474e37e8404a3a309541a151cf8c6208fa8e6c483086212a28e5c1fd2393041c3b787989fa7016c2728651012a3f4c26951c78c5245328e2c1bb200d46f614291bca387010c12051c1a2ce0eac76a51bf80ae03fc04751bd807a459c7b890389e7b01cc79e51bb8ca2093a8dccfed0df546de8a681011fbd00063ab8000a36b04441ce51b380ea0cfa8d8c02f02023f7c8c451af8362001e04a8007000146b684f9038a1cf14a4873503180ea40c28d5c7d7076d46a63238670a34f0e7c11551a58fd61ef417b51a39e4e056a8d0c02d09d644da8cfc04904814676250845ea3370ea4112517b8c7a45ea8ccc7a1045545c60269170a19f18a486751978baa3cea8cac00d0485464e36e839ca25718f4028912aa32301e41f89062a31f013431d83cd04854636415855ea31700b40d58884a313187c8a651878c8a139c017861f22f146160158fd4a3071a24171460b806202522fec60b0bfa1bea89ec61f0c821b1489e914ca16b00ac02b90b4a3030a7c7bb517f8ade3f928bec2b10792090a8bdc0511f3945e68018092a2ef13fc2de45698ad215962b285bca22b4454115504b8eae412a8bac0512259428e02790a2a2e700c47ea512d854644b281dc64d207545c615c863122df0f1c121516d8c9a20fa8b3c3ab22cd45ae3168676a2d318a425f515b8c9a00ac07d915aa2cf189c1154bb987522ee28b2c39108093b5676a8424a22b445409851638c9a093a8b0d0eb0ea1457e3bc87b0a2bb01f4135515b8642024c7f1824ea2b302b419080e88cfb196433e515780f244b28aac26b0bf6090c12083bb05f63e3422f83ef04c9454e33182689e930bec22f449d866e12747a4506980ae41a47e98090a2a301bc052514f83863efa52dc3db14b540f681e84d09edf12fc7b7866ea08f0184823514d806a0ba47e0514b80760ea4115514980ca0f6c85c5047815a03f48234825904a16d28a3c63b0485446688c8854a28b0e44244840490af0dcc42b8672a28717ec12051418cae19f279cc1491e7144fe3188240a27b3e4442a866ea27714543875139807a18a489b83a910161d1c11551378a4a130289ac22b226743ac3cf50eda1da19ba898c28909d244be3148fc11ee21302896c6590c6244ae831826904863d4412051298c7a090a893c63d048144961818240a247068c890d0ad0aae2032864c10d015a00cc864511f80da070404f50c989624324856511d808608f27cccfb50c3e3e6288dc06f054e027a88ccf910455445e2eb8e58a22b1de43d25113808a028a888c40d080e0f6c5de510f8c3e19c2874c64721d1433e01e84c104561484867510d8c8e0a0c127510b8e7a1f841f4510980b60a0c8585107944e28a42c38a20867f0cfc32f8f84a0630cfc81850ad80ce42b2882c431094902ce34380b28f771f0c3dd51038bba2064421481180c641a418e8810a2030e441e750ff8b1a289a87ec2e10c2d02ce05982e2a1f7121c25548058c4202b401b82ed0196201425f50f99576163467150f78ca618ac33c50f5862a0e02879c4a3070d43c63b88f1e87db0fb40cb507d80ca41f2877c3cb0a9143b642990eb9f8a3fc281fc64509a2187481f50e98c3a19c241dc6851075439e31284c0a1cb05ac26950e38c3a21f2870c319049d1cee39d80e8a08f0c6482350df8916080a85ec06f014542a632a9090944b281c0b88a248e771d9c39d4675854e01bc81a46738cea179433950a38a8e3d1a847ccc702e2324a83fc0711f4541e66cd85bc9ecb12247b242058bae0812836c7410f65416679981faa0ab018418c8647049d414e30e866e8cbb197426d503780c63fc43288319206d411e0748879049d40de40a87b5049d40d619a90318cbe09a2817c193032e122c813c5d71e753f9633184da9fb7068c83f41179132045a1dec1e1077909ae152826a8d73018435c4f2180e6) (ReplayFast.packedGroup 6 0x1b2c339885b0eae20346788d0519fa33d48e3821719f601346f6c4b9004d203601881b1000e20326dacd0b1a5600c48d746cb8c8e191432186410d96254c6da8d0b1bb714046824db5a0ba376c6da85011bd936d66da87131be136d631986d90e2637bc6da8ddf8d0a3f9a6edcddf0e26376a835c1df03b616ec0aa90ef02a5064e0ef81dd0ade064a814c6430ce1402602e805b00b236ec6d28f771ab9400e1378297051e36dc8b78d949f57077c0f086112011379602e828b1bc93c6e13f8de5836202526ebc1df03c241ba6a5c62b0ced341e317867c91ef1b0433648498f42023a402c849045100a60148d6c8fab0a54941402980523602324c059033e023a1b9c0ad01fa032a014c8f70052379467c411d9af2137c6bf40299a2e192447b802902021f541b9811d0fa214246a047d180ba1b2430c829509ce19148bc411d80ba12c408082ed005202b43e888051b9a01440278d9f1aaa083414382290f3e1e8c3d387330ebe1d5c064811d011d201608084e110091f463648619052a139c322900321690dce014850102020bb46ea86c9052a341c3a987ad0fa20dcc18a84fd009e354c2848d3d20aa46fc6d5819f0356197c7c28d611a130fc46e14d078c32077c2dc85bb03c23de47c8822920f23e6c6e484ed097d21263d38757000d066632981988fab1924329819909f91a463168fca8c9323dc2dc85bb1e36117422b8649068a1a4413787d5050e0a5414884fd0026005422d85bb00a2367c6848d968fab1a44137845d08ae19241a285b90b763c6c47b8013002a116c9408849097a1f5414482851a0e3404684c6590c5e418430b90290dc521269408cf10c92360c3618683062a340c424885f10ca41ac6a546918c9223dc01486911a121f5417586231f821e7c4328dd71a1601146e84dd7862a117422b86830d861adc3258d4b008a3dfc6e44d4b88ba115c7bf8d049a1312f427e4be9808635a2430cf910fa11f563ea8051008a33ea3eacd0300863662348c45d08ae19241a28349062a23dc0148dd71a121a443118fc10f3e1e8c43287d30faa0dcc36486c31bce34ac32c85031bb201748db84e1033237423eac45d08ae0c540808d2b1efe1a0c36186b70c96348a348c0290b7216ec6848d191b46040436183730fa21f544308757109236640278d4b17d21a440474be983be07740ce81ab033e365c6ad83f1032119266eb86491ad123ee2e592548d23017428190788c934a046eb864904de350c143828904d2196468346498c92375c6c186831a121b0c31182290f46218c3484649a502117418788f71bae360c3618d090b7216ec78d80291a3233c431182871f821e7c7a192870c92346c02d903a8c931a0c3618d190c4600a41438fc11f2221543d387570f3e1df41068013002a116c9448d270cb20ab468f88fb1a4212bc324884f0da6185c3168d2d07a20eac5fc46498c92192c6978d231f56140c6928d11036246fa47dcd1f1a320834009801508b6013c3178d13079e185c1d486d311f62fa442786b517f94a26320866f09da139c2778d211a463494027917f1fca3dec6898d1520eb154c1ec8059033e41d2943c45d061e2eaa940c8f71bcb011427e4dbf863a03f41b94da18ada101247bcdd711ed34a625c850e9a1336849408d2891ef36fc684845d061e077c22b81e109fa12dc0138217068a4a147ca88f71b4237946944da185d20bb46d04f959f2a0c7418c8db09f2b16e42dd8d3706363e52942c1e103ba03e26dfcd0908ba0c3c0ef845703c207746df8d1d1b82365417784fd096e009c10b83451b4a23dc19080f91a71342622e830f03be07846848dbf1a3a375c6ca82ef09fa12dc01382171b4a4a141378501045236ec3cf865100d23d0c12781dd11a2142469c80e311254a1610b8da50c12180447582770cf636f26ebc1df03c2375a684c1df03c234246ebcf9b09f9342622b845d061e4a1c28483431a12077c0f08de51bae4a126f2cd1b1a22346418c82eb11ed375e22b845d061e4a1c28483431a120bb447b890506ba224a6e7c1df03c2090410a85ff004d36be23984949a87350c138828719f9350e6c9827b19f5342622e830f03be078468480271a5208546d082e90a12224c07e8d429a13117418792871b5e34a425b84b91b9e375c01b865100d234246d082e90c5209c47e0879f1e8643842848d429a1336bc25c8dd70ca212dc6e780370bfe090413792891bca0aec684810109c23f52944c26f1b5e12e46eb80690ca212dc6e784df2512204c268528980d219440f081dd0f6641541278d43062a03e2943c1df03c2085c942c027096e13f2941c6451fa923e67c888550cd923de0ef81e111f223dc013528185d63462406c095237e017468885031a45193e2aa880d0c9d44ae331807d225549fe1e4823ea4fb164450d51e58b82479293dcf75008e126a0c6c189031a009a93cc5c90e22075c2e08818a4ef15fc2c185150b4d49d61e69244a4e71bcc37b8616a4e30d84044810aa4df122c2ea818f1cb149b630285fb0df549ae2e0924ca4d317540bf8e58a4cf122c0c58202a4cb1704926882f0bb9498e2e0924d24c320bc2ef525f8f26178292ec5e1020e1dce3b9884ca4b70d84046810aa4b318e48518f9d24af034c0f9525583fa0be63c985dc85eb0be422382f4a47f166c91f52539e5e3ccc240922903fa))) (q (q (ReplayFast.packedGroup 6 0x33e2014c02902b613d45d1845d023a0c2c11982310d3e085415d8dd71f56185c25c88970052056c27a8ba308ba047418582311bae08cc10a8fab0d3e185c25c82b7057635b422b84a51a1a253c1b88930823b00a40ad84f5174635b40ef845703c2047410a863700860aec1228027097234047968d0d12620d9447f4d01897213d444bc1df03c2343444b411d805213d46ba8d6d02b600a427a8ba304de345c680845d08ae00dc6b482e9238e1e8c3af8373023934066b48d75007a18a468091c6823b34cc94285090a060d14157811c9a0712943654be99a062fa426f84e91ba5340e6e48dcd09c6372a5f4cd091ba92e8e687845d02b6342c021830b1a0a340c6b68be91a2e35d417484bd0f461f4c5d1811d0a02140c6c18d330d8a36fa687c15b1a16010c6828d6d051235a2686c11d1ae9342e051815a9a1313746f04d059afe340e014845d0b72115c315867b0ca6196432b8345250a143a680cf71097d33f60218dce99f7349c1748d9e986b30d46904cf59ad20a146b84cf38b7216ec69182e920f133c66a083191b5931260ef81e1096e01140134c3585d236625dac45d08ae07840ee80f90a1a0d12424c84923352c060498fe3207515de02d8577207528360ef81db009a0f1c0e58152867f0a446e2415b82b60cfc6bf49df9a3636c46d5880d1a6d27766eb867690c300ac0188d208c9f1494327433f867e00a4315845d08ae21849048344923335d42708d7890c30cfc014862b250a218448ac6570ced21862dc850e8d971b2c3ea89dd06aa283a3eac35106b6278a365c9d713e20d9c4f546439f72032a19fc02909820cfa2b6c02f00563462260c62b1f790cfe0ad8d7e859f013493a419384de19e20adc02902b6064c27a8501059e13b427386ca859f341426f8d028327056c6b6802903260b3c27684e710ae0cfc6c18503052a13d43628d991a760ba48c488611b7d0cfe14a85b90b7641e46ec861f23121b1432088f8859f064c6b68cf11a1633ec36286410c3e0a2447c91888327056c6b6845d03be115c0f08f9b032633c46858d030d8a137c682850319e60d2407e831d13e1064e0f081df1f3608546b6829509da139c6908dd11b921b1425c80270a0601346a881010056374422e81db08ae0d2469d80ad00ae0c7448c8bb51602245411a8c35023e048c39b8753011d056e6b6815b19f20a54167833f005604042b68193250613020c9c56d19f235b40ad82cf067e07840ef8f9b042a12e4013804d02020a5422e84570a063dfc0c987510eae3d0c3be885b0c86277c6a2805710a236c43318fe51f1e154c3ea49df8d8a429c624831d1a751f566a28d571aca2144086819f1b6205cc1ec8f848c87378c8538dca832700ac00390b50126067469f8059032634c2260c101005607840ef8f9b052a07746ec8dc9214e187442a885b1ef21d5c2608007012614840ce805b00b2190c6d58d611aa606440d58d088adb33e46b6815b059e0cfc01581e103be3e6c14a856d0d96187428485011a7a42d43a98f79097d15b667c8d6d02b60b3c19f810114190cfe0f081df1f3635b46928d210ada0cfc695456d83c2077c7cd8d211ada0a5432090a719fa214c6918fc520c90cfe018856c859f35b467c82cf0d8a0cfc68c8d2b005e15b62808d230ada1f5242bc4f51a4115b62848856867f35b416786c519f20a540158101067e14046c142cf9ada33e414a815b00523404015810113be0b3c2b68cf51b39277e322805d13be024c3ab885b20a613d46cc4d019ada0a546928d190c3e33f4691864500ba40f267ecd6d052a15b6280856c99ef166c26d433fa5060b3e14a86650b7216ec83c91b1227a016c02b80591bb236ac69e8d6120620cfc1f882ce99eb0a548d8913d00ae378c2868d3e941b00ac3ea49df80ba461a2b6c5031ada117422b845b0692215c4e689ed1f2a198c7c28fe51f1e15b4202829f085e0c2c506835113bd215e07f81011a212046034887c901b02b407e88109013018c84244bd851246220adc15b097a35d2365c5011b9112f627a802882b735b4014815b052a12f43a987571ef2216c33986cb1f6512f60ad8295101a187425e8f7910aa429c7d99029202a191c40488571a4637646ee8dab216a0fcc8d98d3c90af14042818d2b216a3512404cdc70a02370a25ec2950062187425e87ff098240e42908d7119ea04040038093033a202402d81db1b6641dc6a6480999ea0404049805d000e069c0ce81df03c2085c404829f10ae354c0298dec90af076c0ee885699eb076c6898d2d0796055c0ce81bd012a016468a480983b607740808007012606740d3805d1012215e7c081570796359a404cd531eee351a321c1df03b601340aa415b901a18746788d01006e056c137828904fa33ec67e86430ffe40e467a918f1a19190e8308d0f0c8620047bc8fc510aa19ac3628d0b0cbe464467b90ad1bb5056e0ad863f0c82190c3238d0b1a1e33f41f990611f0a46cc14f831519e633ec07e82e92312215c3d388090d95056e01b861d03be076c33890cb10aa33d47bc8f91098240e48e385211a1a33ec1e5804d02b5203630e81df03b60a4c6da86712196215442d8f791f221d5c4068cf119ea00dc8e384c1207233ec2908d0d009a0f340ad4db5852619043228def0ea636d44068dda9bdf191c322829303be07847bc8f910ffe) (ReplayFast.packedGroup 6 0x263c09289a48bcb04b409389868adb195c6a544d18f3e1df40b9433f842a0124013425d81fe024a04bc09701cf13e46c0409783263604014811d00aa0cfc073807509a2342c04b8da51a3600ac049875710b613d44374097832600a4073807509a2360419f8d0b0ada01cc02a811d0c8e1794430802b005a34746918d1504ba34ac68988111102186c68f80971a591796323802900aa04740c980930ea23d0c88685e506363f546dd45e58326191c08e8fd51bb115b60148055023a36f46938dad1bce00ac58044d18a12039a12ecd271a2a346c69784e71071039e19f802900aa007408e81931b02039c31b825d1baa36ec69e8d23015a214485a87511e861d8c82a8dab01d20c5418e8dd90d0a410c7f3425d8052015408e819304ba139c32291850c8a139c0c98d110e6a1342269c61d097d09760148055023a064c6c08dbd1a4e350401586e301261d447a1825d1ac601e46d682c98ca220fa12ecd811b7a350469380290dc620346f3811d067e02040af807f0cbe097418a86850d7d09766c086e300aa064c01580930ea21d8c86940e7867e00a402a811d0326360422e845703ba3fac2b68d0b01261d4c3a88f911f8a0b24258825d062a0d0c12f807904ae039c6de8d9f1a4e35046b1820d236e0ba405687370bca2d2c0b784d281cf12c408e802900aa064c2b680930ea21d8c7e2864509a617cc69a8d191ab602b4073816f02e223b439945f3823a00a402a819301261d447e2864509a612c43b18753041a17cc69c8d1d1aba02b439b816f01cd17ce0c986451b0246c48b98856859337546dd8cf30fd2366a12ec5f3023a064c2b68d81067e342c941802901020b2412e8079023a01540c9856d1b020cfc68580930ea23f143a98f91003636f46cf8d271a82358c8e391b7101a207c6e686271bce37ac41d8de890a313b468446e389ce138427a8dcc8be70cfc2b6811d032617cc6828dbb250636f22f9c11d0326272c7f5811d13920d544e8433f810200a403e833f0592115c03b845d068601540c98d810a0213d42f98dad1b26369468d86e31b5117ce01480550be637046f38da31a563744371c4ed236117ce2b68feb0052015408e85f30f661d5c04986e306422e7c4288c3509da33ea428cdbd09da36e22f9c64d2076093c1908d38867f00a403b807d00f6015408e80810326360419f82cd0a0213d42f98dc11b72369469c8dbd1a3a13b48ad45f3832617cc4288d451a8234dc8718d3a90a313443a887571e86216c437885122da379a437cdad1b62429c6d445f38326360427a88610dc617cc2768d011b52357c50688511aa21ecc3ab86488be71b8c4308d271ac636b46788dcd015a13ac2f946e39a8213b469d45f38be637843a88a0d0c923552268d0b51a2d0cfe19f8dbd1a3a00a403b8d3900fa369402a81931b0213448ad85011b81134627684f51b710cfe014807700fa064c19f85011f290cfe22b802900ee117403e8343023a272a0c9cd8104de33d40c98be9112e134441e802900fa09bc0c98be909a220f4014889700ea0cfa268c4d11b7a0a3c6ca44d1852a0a1c6cf433f97d216e42878685032609bc22d85bb112e197c19f919109a20a541438dd51a82367c02e80ff0c6e20f40148d27003a003401580ad1fce090c12083c905ca1b8c863831501d21d943ae837289a3064c19f826f1a0a35746dd8dbd20120a3c3228d9509a218dc41e88150052047468e8759001a00ac0489003033e353a19fc33f052e0a546db433f867e36f2327c9df1b49064e0c9865919fa09bc315883d00520034121864f19f221bc1e48f5d227d21be6a1886f1b49350e13d827f1b6d20f6024883c99fb193c67e8d431b4a365413a8cfe832718ac0c94cfd84de375a67ac5291b0123fe03a88fe97d3193c67c45298c9e33e413781df0b7607745f486371b8a0c14026800d00a208fc1c38cf524fe10a421b854f1aea36146a481910a5235640cf8aaa99eb09bc33f8c499ae20a5c6bf4be984de2fa46a98dd718920a2c13f8d929893369c13a8d9697d335a41478d7e91ff07840ee833301f120f631b83090481193e5f488ff1ad6196441e88ff1ad601bc327826f1ada00a467e8cf491ff193c6b8826f04f209cc47f4be98c9e09bc6b88d7f051a0a4c47fcd691b9635b2327c26f0b7216ec6e4819d038e07340e08dcf11fe085c8308c490afa375c7f28be91ab235e46be8d491aea3624033864e9baf18ac33e48ff91fe09bc33f4dcf84de01ac03780711b9e23fe13788ff1b8e372c6b44dcf8b72373a6e9c03f014933f61848cfc9b9f43dc2874dcb808637126e4c26f014d371e6b582771afd371618292249b87200c8584db58c7645f26d9c627076244526cec2b92281366613d8319034a0f6c8df8fe3049519ee31882b50cf5359e3d08fb49acb3d147e04d6189c213426abc04701b1354e15f867e9a9b00fc0514d4783be078410b807d004d34fe7ef8fc09a630fc413245f3841e1d8c7a1824f0496039c2f9816d0e6534962e881fc9a4328a4517872d1421343e79a84949a1735fc27684e71a1313d46e44d059b7a139c6dd4d0189da13bc6e54ba380fa454a498c7f9092123fe6b68d7f04fa35aa44bc8971b4a0a546d6489784f60a0c6de486f8522369a3d5c31b0f5640ea34fc4e510dd056e0d385571fa504760148d6d1a2e03f40808d3300d6)) (q (ReplayFast.packedGroup 6 0xb4c1f04b8996c633cc5c4508588ea125c3fc87bf0ee242143fb512788ca118c5765085a10a313a34cc0ed1e751a565a08cd70b8607a22f3c6990bce1a52892c7311d8d4456398887aa21b1cac674506fa0de335a884c72710f543f62e98d14a1df05241eb50e78f0e33ca6cccd99079d05d60ba80eca1c745ec27e50e1892e118c61350db85c21a2a86ac5091e7507de79980e303ee16c40fe50d3a4860bda867c0c51c79432e0628c26a15f08d41e74d97846a0f5a66ac7bf0ee236ec6128b3f19aa031437c81491b2d424e6798cd699ab30946798cd4a10b075c6138cf3249a0b4c66b85ad2109313e5f780c519e60794627811b0df2365e38d83d70d1a365a842c7eb071233fa83fc2d1064541e6188871307ad41de0a283ce99eb124467a846515d941be2e181eaa0cb2ecc0718b54826701ac03981d0825f0b7c22f40058266001409750619a02417679881faa0ab1744829cd0123aa07ea81fc77106ca40e281ec21d07ad40e63fc84969f1348a47c48d2482ff05fc61a503181b6080a0fbc1d91e661f1c0fb87ea9bb717446ed43e187c20c92815c17b21b540a603580a286531f2c1944f8f9f1e316a808c0d703e503ce08d8081039d03b607980eca0170e243f5500988fa07f277fc0f5215d03ae07880ea8297052c92b4e639cc648b477f4db181c611f46d850039cae48b474e4feb84923a727f2c7c30f193f7e2c48cd69f7304ec0a580269f67328420b8ab69f571e2424b4f9582fa30d2342c68506193e3e0718b949f0b0d641b88c5a9f03011c8494f7f955e05c452940eb81d6009a7bbce591eb2065a7b8ca8f192e05a45bc496787a20f4c4b2c04d04810f7e4b289670c2d07de19183df03ed3d5641e83d49ea704ec0134f4586d60d945d44de9868a37a41a44f1b9ec243f422f4df188e611bc5bc4def86b20d945f74ded809244fa6f5c07520c137a603a90629bcf1e2424c4de598822f0c1ab8e551bc72f0c6208c8d245a378612483571d3537761ca845e9bb7038c0fe4dd982e207da6ebcc5d01c62e5a6eacbdf1ba3022455b4dcf87763d226e6c4f91ee9372e03782649b930b6404b8f53061537061c18eb69b7b0e1c75b4dbb86e20d946124db9861a0eec22f4db7829e07ca6d8c5cf03f936b606b830e9b570c9c6d4c0db1e75369e1ba8eb69b4b122c22f4da3809244926cfc1710b9e07ea6cdc4210931366622c8310870b0c4c18882d90709365e10e82f49b2b0a1c8db4d93853e455239fc7110e7d15de13d85769b03016c6cc4d6380b63c6a6b0c4e51bc9201601a88049abf0a248d84d5d807a44c26adc66322b9356615191569aab01848ad4d5189be40fa68dc47f240d23be2e388ee9073190441c47379a361cda1d8c62707611f561ac87d49a9f01746b04d4b8a2a48fa324c02d0c91351e2e891ea800f00ac0034d4589de44226a1c03923353506144913c9a7b00f48974d3b807644da1f6c11507d934e603090e085af084416b44f3896613ca3f6c4b30fd91fbe25987ee8fe312cc3f848678342219a680c5d11a0133ee23d8cfa9a6f01c46a64d35807a45a2697c069237534b632b80989a5713ac82e4d278076439a691c1bd1f01347e03691c49a3b01ec8bf46b784fa4152325c6c30c960c7434186b6986b175c61a43098c6e0c22088c3c50221346e25c8d469a3301448934d1580fa3f92689c051202134460ed871b0d421a6c2de851b0c2d34262408f331e5e3422685c48724d134262e88d0103f61bf40af857c9a0b09647b54d0389363dd40588f7c9a0312043914cff82921be41e94cfd84aa402a67dc5cd23bd33d62318365092133ce2e1924c99e317447998f2f03f60f743914c35891a03dc1054be98e5a17242ee4bb58b8e17042ee4b9f831e437a1f0cf2f0e4a1c842d983e10fd5105620a84989603173c0b481fa941b16342f049df86d221fa4eec5cb0e221ca42ef873f10821aa4799878301b607f248ccf5d0d4e13f4189863900a23e7437c8242922b1774478c4270e4523be2c38f5491db12248e8489782fa122c2004881868a0d2405891ee84db01d4136487b8d4e1c62437c06f054e028a430c04305663712184c0490612091242bc6331bbd2146017861f110904460889192907f016c886483b9ef23e4486748398c32435240fd07f0ba618bc2c085150b791cde317807d1f3a44ec7d1473582d205ac5bd433f83be078419f47339a2e03ec69943b1876208aa371c3db04a11306039819a81cf077c0f088f111de009a04bc735012e01c439b4097812e33e40738d8108ba115c27a84f9103e00a4037806b06861b8c2608d6c8dc701ac69944c180de34346b5831913d90b0e034887a81cf360431592091b02130404b819308ba115c1a286e30e661cd40358f9501ce0b0c08e845d13ae272c15d830a8587047422b82e50cfe0b0c6814735812e33e2399cd810e6a360431589dc8dc716e467f87330b7201ac28740979b02025c37184f51231207e27c811c8c9f01dc5da40979b02025c31589151af2360432784f509f22182327c0e71b02025c260805d0326047404987511e8635b4315881f2412132c3278f952375207e02e811d01261d447a1802900ea360c81d8d6a901b17cc0d5902b0f4d1cde07380288e6b00342dc8d4b0ca61cce287845d08ae0d1494246e3812e195c6a58d808be718a48a545e58bca) (ReplayFast.packedGroup 6 0x6049084269884232e211dd11504760dec21a84a5086a0dec229845523ee12b211dcbdf04d20ca424282d906ee2a0434e86a30d1a10a40c98f4f06020e5411d8fcb1f763f0a11dc2690652121416c837715021a340c98dc9085210dc1a28783047601d46e98dd11ff92a0618683c90e350ca61948bde8813128c38c432984d20ca4251887a865309a42148437081237dc73182691b7a35b42048429086e21b45408de90e260c040208c4f065137de731922d04ca01e41018e4c950309a47318409085210dc4368de9047200fc189486d9c0e21b40448a809bd309a488f91171bfd36f620484aa86030eec18048ff824a491a204c269093e21ea134c3ff04d108ee16c8659047637a2194c23922d908ee7e590f704760c32134cbdf065237ec20481dd090e23fc6de8df7072209a422f91851d3a0bec8d78e089bef1ccc62e8e0901122ae45478ab504921ac48e98e9c9b7b445c6de806d08b2374c04f8239008241e247fd15508111f3e66b812516811cce7278ca0881337ec1948e670e4e128420483910f9e45e47d3901d05f60c0c22f88ff0e6633e23e7c39108063ebc6de87cf1ae245a470482fd01f638fa3e7ce8b0f9e45fa204c409048e099c8fe9233245a09946e5865900f237da733c4a90652114c24191bb1b96399c80e83050e3137ee2478dfb090e4742700c65f0d7d37ee24791d10652120c8dd8dcb1c010ca61948487094a2f7c6fd8ca1072209a444b4dfba4d231741248ce907b21c2c6768ce10d621c0475391fd1dd90ca66fd832923be1c9c250919b172e33b41c88727069e1204830824718ba038c6ed91730f32117c3e5907e9f4f3e9c82d51df865247346504e678cb2399a194c329172d474e8fe8ec286532f7c1948cec9bf72e5c6fd91d9095a1c9c8cd50618ba212041c884031f5e417637e815f20c137ee5ef83d920ba091c133922d1b9619647318dfb01c63172194ce6308f233a462e82490651398e1ab8e62a0cb03b4102505d97be378462e50558902174482e92289ffb381c7088f4f05120eec7014f3189023cc27d7c391080139366508ab71bae2e5c0b38e4c9cd73ccc89743018602117a6ffcdff085210d421b8e6b23be474c82a806b1caa41940718de116f139ae0368073241137fe2148435086e48847358dff06160c4c7d78ffd23bf2ecc61d8a8116de316c0b3836f1cf53ff68e991df1caa43dc7e190649bff3ff46e99207176630ec5408b6f0112059c6ff4e6b886e10d421492210472027c735905590da474c5318bbf20aa2d52910d0250322027c00f80f9241339ac903c86d23a6419472a486d9bc20d5c4368a8ea40339640398f3aa3df027c6e991eb808207ca8efce9b1caa0c847584e6b97662a040448e071cc70dbc62d420783ba081c1014e1d81da080a700c24704ce48cc132922d0cb201e470e8bb318762a045b780890832059c7004e1da3a6398c6fd80e316f238745294e679f4e19e2731cbbf20ca393473183dd1cd537ee6fd8e63052e399a8eacfaf1ffa0c3a70ec089083238728e9c35717bd1f3e11d87cea3a3129465c5189807e02827d3c23b0c5a0f42624cc4919f109a61c8826903ba0e440be818b1b7a3e9c7a4901c9bef37dc5408c3b011210647044df7a31237dc7c780e31732294c35884191d8537de6fb900307ba397a8ddd1bb1941471603591b3013d46ee7278b971d3a0924540808902ce382473e806d1f0636f28dbc06b014646ce00780f8881312a439384092337462461d4409a3362a045b780890832059c73e8e09204a10228cdd19b08ee3a7420c8ab514a6454c55c51b18a3e16f21f2c3e51d3946be13a8e8ea33709248c451918b9e120467d817120b9462664f8b791946461e23e9152a30b3d24745d185051609fc74551859c0a09cc701517fa2fe0a0413f8e10a2ff3a9414b8e049ca33b7476f86c11db5393e20c8ab69bef37dc72782971ca136f60368dbd013d45f61c8817d04d2225a0bac5d71cb205d479d4405851a3a2a134c4050cc209a403a8202a2f3446c6dec2391b7945ce47f8d329c9701d403c8e4aa2db00fc185432981c6376c35883290f3145a66b88e5708be01cc7d74f3185b20d0c7b580db0d523cc4692515d890e12928adc3490686197c8abc06f20c5455624384a89ccb0dec2564e499c92387c07d8e64a2a71ac46ed8f319e6248a28a5c18b2401450634686d0a27b173468d45958b2a06e289bd025223d44c60af8e58a25f174475550cba3fa3dec9169250a10b48cc7bd826500f215fa837c46f082e125282ac1671cf536f602083ce99ab126424b84651486105c58a4c4f88b20f52210cab708422f7a0bfcf4d02fd2e263e18798966f0d3414e834895db1ac4910472187920c321f0cc5d1bb62e5a0bfd1151b7633b4886911502fe10e43988dbc82ff33b488a83e1224e11d488684970fee3ccc797872102fe2c541c884891f2a4154566417f9e5e3ccc67d8b3702fe174c56685d119e234040fd92531ae23aa40af83e50ad20e1c0e982a71d391c86676910d19da44548938475092e1fe43b887311f5a432c83743e1a24e11d4886849707c21fdc3fc83911e663cbc3e387710f7e33543908aff15da376c35882d3159a0c9412388968e430e4467f8c4f1bb61ac45c4872102fa122c8e943e1a24e11d438884970fee1fe43e38cd5210a2bfc5768b150d62)))) (q (q (q (ReplayFast.packedGroup 6 0x30340628b1c878b0c541cf83c5059e1c4c7c6845f1d1e3b0474e832d065e188c72b8ec300c2193412787ad1f2208ac01e84f71d711a56194869500463ecc436c7311bc21bae43f8ec68d2b29c411d8329196e008c37c92370e4e1bac8938df119aa1fe43b887cf0d291bae65c8329804608ec1948f750dd610d4210886d0e2e1c9c2519209184e2d8c5df80c517be44dc521486d86521bac01186f907963dd411d87cf240e38da375c3291eea07dc2428023047612941bc91c5184e477c71f432986521bac24d83cb0ddf373438d46eb8476008c19484351ba6108491b84a31baa381a194ca7103ee121401184a506f247146b884a90e2633a4760832909360f1422f832f1d861b0433f8ebe865308ec01191c51ba63754704402380460ca22f4c6ef0bd21baa011c1f70476121421b8f6d1ece41dc38d926908b60e4c011814922760f5c6e28043001a066c0e74023994207dc242922f0e4e10dc0118f4d0476309c5cb8ced10da481c5a08cd719e238fa83bc1f7090a48bc7b6843700461be437b871320ee438c8b4814508b60f3a8b4d077001a051427e911303aa073c2b3859c80470ca47a681f7047610dc7b6802303c2116c8b4402383ee121421b8f6d1e9a08ec93a8393004649fc0068145007e07540e785670335008e11d81f71e9a121421b8f6d24ea0e547b0802325021c6c3508a98a50308ec01181f70dee2a6293fca71047607dc7a68485086e3db493a839308b21be41e280d9002e403464685d3014616740cd81d0a4eb04bc8b4526992ce1c6a5bfcf9f16fd48fe00a927307a601341e851699aae45a2919c5170b79008e011801501b141de7ce84fc8f8f1f1c06c81e108bd08d611a9076a45b174424081faa1cf1be438d4cf199e2439a910c48119e147be01f886e9a4b120469247cf8f9e2ada078c48d23de03c40368202a42f2dfc02183cea19f022c7074bbf977e381c58a8dd3219d44de0b380891cf644dc7034fb39f6632e28ffd0251f7d47163998bde991b32341a651bb83ba3e3444b518385be033c05b4f458172460a6ddc6310c5a0f5a65bcdbb181a0da465b4bc39e8a2f0c6064b8d82d6059c5c65183823607ca88bc6a901b60d1a5e1c36117851c36330870ca15f0b7c05b4df78432085c1a243e7a3fe0f9a5bfc3cf222e090256dd0db0c2d2a6635d86bd0c2d062e797818b0d5248a20c5c71108f207647998f2f1a4a0f8c06d87eb05a20d220c3c18b030e009a1bec0f7186a0df403c834287c711ec2e88d0107c607ea436cced08f632823e3c45905be036402390ae884310845d4836917b910861b0836f18490df6210834883ef08ec3e381f7085210ac1be842d10d929c627c871a83ef08ec0fb838303ee2dfc436c73104761f1c8dd8eb71bc21c5c6f18a9883ef08ec3e391bb086e10d40fb849f0946029c5ef8df710d907de3e38435086e08ec8dd8fad1bc231740fb918314e22b6c06283811c79460e62e81f7070212ac7038e3d090e2d8c07191c51ca907de6e983810956381c24381f714e137866f08716816b02d48c14adb9486022456d52099c7a128c7235207984e477e0628b409ba7374c01f801701b129c6538808917512efe5478089177d47460368dd296ff1f1c11d817f08720df45bf51bb97de10d4620510d89f6153a3e3d10d0f8e1cc28cdc51d0b791f1e8cd87c703b6121c24d927b1ec204ec34cc5d711321a628d7c463092d467e2b48e0ea33708ec62e8e4f184e40f61698dfb207a2e5a8c2c24708013ffe37c8ffea2f31e5c8b9c08703693d4e0ed927b03e23d4c24d5169a22e467c1e7514b894239521f0c3e119d9414e2e884811e663cbc8295117879e18ec1e9510d99da08ec88b8c4122960e0c8868eb6a297445c65c4def8916452a6d2c3911b4933ae6ff8dda988337bc6758c40a22f45545cb823b18ba393c8aa8c271bf60b4c81ec0e319da409c3e68dda9c9b06d408d849a95db038c5768dda9bff1e6c228496787a218dc4b341b38f2e021c0d940b38166117a6d5c7cb1b551f1e3e38b4099d70d641a98c0c8f8f075c3e3823b18ba393c6ff846b018a0b4c81e8e4d07120e4473387eb0e2216b4675924d0f1a1f0c90b868d0e35424e7f282f6a0ff091c2014d97828a365a83cc073032140f623587870f7a079481e82f09c9b11ac1e883d3043a046c72681e4a07b046c81e47c78f8e08ec1c18c5d0e62393c7d3ceb710ff378c65c47c7968221fc37c823b18ba3e9c613909305a60d4c3c387c7204f33b46748ffd88fe1ac41934fbb890e3cea7d3c48719b13d3e8e48d249ccf11dc23f8ca29cc7175c7a54cd981b6409a43fcdff18ba1be46fd8b971682038c1a98e6319b2170c43f4e639bb61e543b8909283ef37ec5cb8b4105a60d4c23581f70f0e424a0fbcf3303ee376c6514e4f86ba0d4c6124e4d9fca0bc26ffc23b184d37ee23e847f173130a65a180c518512d8e5b180c5159937a68bf8e091d3a0a0c75f4bef97de0d4c1ab8ba897df2ecc1b08bee9bcb0c1c75b4de3a21a33b26f0c3cb093537463988fac9b931e2424a4dbd85b20dd4186476b8ed6042a656c5c31b792a6654c8b1d07961be4736812519593236845850e96ff32345e18c411bc637946f080e304ca2dfc0bdc17b040936f609281e88d4709dc74e4263a4e6009c131818b1f5d108635e906306850ca60bf8cb88603) (ReplayFast.packedGroup 6 0x118424b87f90ee20b3c2458ab919ad2dbe43d832696c714542cd850b0af52cbe0938b2e959b122c3588eef0bae4352529cbdf004632145a0832714a631741bd8aaf22ba175c24381dd1cb248045668ab70246008c736815722763a7a5a1c23101aa0c4a566c35d19d12ae60ee85d70b7a22647ae86a70a3214ec27e80d501a2061c70e4aaf890e3da2547c16b0f9d294e193837b090e482a193c327184d24de2078c84877b12c46144327864e0ef4398486d80462dd464186eb190d0c9e5ef8b41077a24dc19383bd10da0d3c43f8d8f19da32e423a90e10ff21dc46798b3e864f0ef41938937996e3e9a193c32719d916a665c841d156d0c9e4368327069e095423583bd004616a46358b7519061bae23a85d10e563cdc24b80db0fee3ccc79781fb1a0248a436cc15f0dfa1aa47b245a9877a21b4193834f09120954062802310fe391c2d486eb172e1b641d683a91de62d8c74c46d98902391c388846b03ae079473a87870db2011c79782d1201a48a4354834c8b5310cc49b85a91ce90ef65a08bdf159a0c9c0118c85077a0da467443bd84120de40628727090a2bb471e8b4308760ef46b68e6d025a048c5538a5315722a3c8c8913b155d2d8e31d804904892d0e2429230967f2e5c6508cd723222bfe89d8ce095db0de4242920a959b0c9c3e48bde90db082419347c9890a4862193c327184d1eee3988eb687c3120c21784a6864f0c9c3dd83e1159a2bfc59f82d30b5a2d0a3ddc3691c9e316a1f0c32700460f845ba8c8318660b4c64385ad88fa2bb21f0c3e1064e2dbc62f8dd7018a12047a743e185a60c9c6fd85ad0f2a0f82193cc271682317463d832718820e9465c82d30b5a1fe4062846b03ae12443dd86d90e2233b22d6c0c50ee2355c2d6924c8f77031423581d7249a07942d683a907461eec17846d988ce21b21d2c47108fe32ea193c327184d0e8636c926d0e110c9e5a08487004603141938bbb17662fbc5f08bdd05a61c4423f86b11aae1f2466c4327874230ec5b18c5d18760314011835322ba10ec64282d308d6075c24383a50e4e35bc6d58d57110e1f241938ab91b3e328a193c6b11a360c9c2e28da8874b0b4c23583a50e22075c6508d9f156d30ee7338c3b08f6317a5b1cb6318f5336666c83269b57075c55a8c9f1b3f048c1c5878f03c931ee0118c8496c731741a780c5090e336467682d30e22355c3e490268b53048c55b43a1890e10bc25283a118ba11fc67643a588d6367c55c43a1869e121c0118de10e4e49bc1d08c83190e30cc63d86b105a644f444585d71b550e8662e834f085e121c67682d3018a11ac0eb80230e22355c44383a1249a16a468d8ce887431e1c3c687eb0f860e241d082f11bde38fc1d2820702fa2d8a6f0c4871ba710bc2544d9f824607943c687c321a5355e23581d70ee21efc39e81e5074a0bc267ac2551ec930a6034906d1a5d2f0e1bc8485085e2f0c39384a69787122412a8379085e2f0c3cd888d1a0248a437e86a924752f0e21783790902174469281fb01b6057c5dfc8ed08b233f25bfd1730f150ef61de8d5696c738fc7378937808e434249ac39719f902d619e80b490db1e1c3c687eb0f860e8622783a105e11f3e23d87011ff233ea3a2c11f02521d123e3cab7082632823dbc3f506851ec631882428edb0cac86e46a38f6e1db22bacf331e5e414c22c82628847321420f8ab6859f11a42e1812d03d109a6237849484c712047c4423b88f2367a0fbc77103d105fe028912882bb044422f409f8022006404f413b861e0c34097c049228d008e011812f02761034214886c827708ec09781f7004612241c881db08be0b7c7ee8f6104c633f412a817f08061cc424d813b24f61c5c167896f02ba009c32a806d0595098e11d812f03ee008c7a68263178609a21e2c6a31d7d098e24d839124d20b3c24481db08be0b7c09d8fdd1ec249ec7ba8f4d19e247643938f8d1f5e098c1e28e8f1d3a09d48e88e0884c73ebc1c8840312de49cc01382630caa01b48bf8b5520c22f82097c023047604bc214842d085632dc1c387310e2e3eb41e587cf1cd904be0fb8023025e05fc39881f7004608ec1c884890f8e108c9038d16884724d40fb8023025e09541c8823b09121f1c18a845f065e108c11d81f7004604bc0bf8bbf04aa12246148de320c208245b1442384de0f641cf8e3f1c76391c721864d049a1ec42ba8de3084524d611d81f7004604bc0bf8cb709120e443e38e3d177e1cc46f18eb682ff0de48ec412f825e08ec210817f04d30e1c1348ea882ff04bc11d81f700460e4424487c723b212a493486f90e2605fc0ef84fd1a323fa41e7417f872249a437c84891ec23f7422f8f8d065a100c7d78b7f0022003491f8705205d04be11d81f700460e4424487c719ea3db467e823502fe06040bb8937126a2efc0138d17025d33d611d81f700460e4424487c719ea47648e691bb0e4e49a43898dd303c2077c68b84fd18522d8c25b8d1920c20f3c10b825f244d374e11d8023072249a437b8cff22d133d611d8421070e05fc5df8e3c8f8f33d406c87c703c249d267ac049008e0f3a678cde10951008e0fb8209004533562b38eac8dd71cc43754c0d99421a5667683298e023382011c02306523ecc34a8f75047632dc3988cb91be2378c67a8e47184e1fdc5b18c29018a2c547358a42977f)) (q (ReplayFast.packedGroup 6 0x11942318af09ba7279c4fa8351142536ae673858719bd36a6939871a922b172448a4da787260e548d84d9f82be0be26b7c5971331355e2c5908e998f18dc8e149b7936e0d7c5f74937926e16342cb8cc6878b0f147474d09801e003407c4cd9a1fe2662668c77103d5331659d823b162d32ee76d8ea305023af265bc0ff01fa37ca657c17105f1327e038804301452ffe3c981fa85f3172c17c81fa94072ffc5019265161d320e5338597179531ee44b8ab30b0e2aaa566cacd196931ae2c985971989317e03980751f5d316e1b28b4a988349f45104c3b94aa164c5c54c339722161c5c54bf78b9611cc5974bef969e2d7c1b089bc977732bc2c88ca8972b2a742c98cae971b11f447d4b6f8b96171c5c84b2f8e9e07f2566c587195d25a62e5847324a924de559858b154924d63fa85e0912f16342c98cd090db18442ff86fa901b432c74d47e3a486064a3eec0bd14511f661c583e88f73060412f84068e2b117c1f58342884310847b846a380622032333c0950f423f022d6c06b23660282260c01f098115d600f907888432e347bf43f987f21082211ce3d1c0e03ec72a401f803e006407c4421822a1b7c1ce43b981ea0d1a0f6c4690b8607b21dac43b1cc906ce24384a9095610ec0d940b3a1f602cc1c0439b827e495a183c17712690a6e2eb9130853310d425441b384120e0205ec0bd19d9059623f9153172d058618390fa817b21ec05e415d88fe376a07bc123165d03c62088fea818712242ba40bd98f602f40788c270736008c5ef821f018602e47ba40f1817a0e6c61380f70046087c74c91db243e1c52061ce4720363a6205ec0230b5a321438c868d00460e6c38b91db0dca21fc5ef81db084233a46138467043e1f6424280bd19420e2c20883b50fba1f0c17a82f301720b440ae81f2817b0f648e68315043e119c4b6896900462adc2118dd50d4603c405c80c3017a2e5c0f984810ba2046c1dc81b30fba05940b087b90e820a6414d87b30cce094a3eccc27073610841c08c5d21f640f2078c0f11c051f0623d85d102ce06ce0d981fa8d471a8c17a87c50e9a49c2351c6c705361a8c93846eb843e3a322d6c023190a21fc07b839b084216b4650838b08222d049038c2708d2087c38c87170d1a1b9417a87c1076916b607b8b41240e309c10f84690e321a3417a87c51e46079409191cd156d16a671f901b1d1d0e6e676826f0736378c07b85ad0b5233a41b88da704de0e6c2d6802319d2123c49b847510fe1f645668c5c8b53008c2d4848f126e103443f87e304aa1bac44b817d24de0e6420381ef0e0e49b438b46eb891e32dc0118ce9126e1bac5fb846310d91bae011848f126e11843758b968fc7123c65b8dc08fb32e5c8a98c5c8b53123c2d48c848b5b0e6c247887f01ee16b467483711bc91f1e23083b68b5b008c642839b08c2123c43f8cb709321fe407b87190d1a1c5c3728f75093602e408d9213184d0b5616a80bd05ed12b62e98d08894f118424b417b81da05ec01343e985a6119c39e439b97de32e407b87190e2e1b9401183e906f61a741f0839b094e10ec256439b86f618cc0ed848505b23d841cd845f0dba185c12c8a991ed5129e0118c8519da1f1c650838b187633a462e8b9701c616b46ed84470f2a1e643ec876f076e3d145b743e98e2e1c645dd8b95090a0de4253840d087633b40118c85004633a461383690e221a3431986e503b62e5c0ec848107d21bec36e845f05a232841c58467234a1fac05c87d703e6046c1db43e999422adc1c5848102ce44bc3cb87e307d244ec34a4b95977633b45ca8c5d172e16b41698c26984b104c1db4b958046320c64f838b0e22008c6128c5b1f1e320c5ca846705a637ec69281d91bfd30a624d927b02b12fbe07b8cb901671c6438b81db090e45547ba849b095610bc088837906f602ca36cc0db0db12f7624482550902174467e905d08052eee2418dd2967f1e543cc873d0f960e2483f832295b7175c0ed8f6124f63d6434c430b84620c2a1cdc39b08bd225e12a8433112d22b606883108dc3008400d80f8889f113c1c4918506451a0620983e88617035418540f781ee33b21d2c6e10a3a0e72193c6a702763d7207bcbdf074a0c9c01180f70d0221fc45689371972321423a8461092a1fdc3fc877116820dd416c82cf172e098c22b8b3e915b22b45cb4937997224dc65049238732100a456c37504aa122479847c986ea09542448f6a86530ca4650468184120e921cdc611004a0e7207bc3a5064e03dc3e48727090a0e6a131cf331e5e098a1cdc37505b21a043538f5f1b7a03540688b971e62095c12c896f042a0cfc013845f07362a6456d40f781ee2d023efc15f186903de0118327074a077424282d908be0e247b083750d021a9c7ae8f5f1b7a1b9436e80b9043a1bec3ef892301ed1f7e3408f6d06ea11a45dd87df1e46079409188ac977711a424283b5081a1292456c8ad01ed1c7e354871e81ef07742eb80f70f0648cc54c43a5874a33b25b7c35d020d0e961d28c5c95ff0dec52943a5874a0c9c57f8dfb10f61c9c8a98ce895ff0e945cb4a538906482a2d6c35d0b590e965298327074a33b40ee80231972321461d910918ba11841ac84970fee1fe43b88b411e5e0b3c6508cd719f62bfa1d2cc5d14a62dbc39383a519720d641938023190a122c0ee8f611682) (ReplayFast.packedGroup 6 0xffa46ecde31e61234e21b9154919f11cc7d748bd8e2e151424d460d812e18346b6489188e2125a306c6c91afd14a67c485e0896f1ca425b450599a2210a25bc4811c8d039e8cb86070c1a1afc28288bd0d52121425c801d002a12dc4488727095212ac38c88991aa60de42948d0d01cd2246104896f0b0a12e42f08841108e3ccc797876f0e9622448d288cf12fe23a469485cb11ea2bb44978479047607ec4b1815f1bfd233e797820912de12e42e4872508f63c4446e88d31a522bb446751a58972255478888d4a32f25bc28287311276363c44c4f3586ce1eba785c5c90b9623a24a7c3771e1522f645e850522b122f630686070d7e08244b785ff0d5225544a788d5117a1ca424085c10e7d3a7e74f8f351b5d1ebe2e084650f5d3f1e7e382ce917f17042df88bea30b169c2ff517f9cf212528bcc77119591bb609386ec8f271e4c2ed5173885212a23c8c2cf0f2214ba2a7c4b709761be42a7516f89c238428b4c7310179457625b84bb0a9545660ed88988f131e240f45157872210a41e94ee1872210a4241840083f3036c0fc4e8b88fe391a704cee11d7a0eac74948a982be1bf42bf420b9d163822082c15f033e082c06d8104884f109c2ec4891912248a4454513d86ee3d7a89bc5ff12a544a64b78597116143fe24391969fa310dc7f94f0b890a3f422ffcf0b2252138c87f86070bfe12dc33b8ecca25312dc87f84b91d9143fe78584dd09d212e487f8ed2a0bb188c82e4f0b9e1643fc76d4f0ba25212dc78551318c8223da894c4b91da13c2e26f8eca929321d4374493b929224ec396897e92931cbc4a44bef97de139427784eb1e15389e26e84e31c4d130e01e84c2a24f12dc25d854892931ca44a44e2b89d238aa888cecb1da2138470750ff8c0e17fc33b4de1885a3782694c66906de023436781090d52036c69450e58422084c39e50e188ea1252333c6230ccd3f661f78fd8a12f01bc84b408f81f6023a86ac05921a9436e7a18fc521ca42e269fc05d005e34fa86ac02f034a0a2c04a480380b63fe44018e7ea1a73ab470780ff1cb5427e37c8fa69cff188484f4557a1a62d622aac5551cfe156476c45558aae155474142858c460a12869c6691735212e317884aa1a32f7c674866919910a1617582851f81432602d827b0f5542be83c854ca14b0734052509f806e12fa847c1a92241353e4298fc50c8a353a844c05d005a06ac04a409f813e056283fc1cd014d41e6026916e877b083c1de47b590ba1ada129c7b504a536868458da11a2941de02c81a50c15133e26780948cc3198438347ab8d861eaa836c05b01f64562649cc931951417e84f905e8c1713b430548f78c3223da790c56f03863c82830c4f51dd541761758fc0a07b01bc02182a10145409e396920ca01b187426f9014a0130ad46e24e9d8c620ad4182823e96ff278c4e8835f141d0dfe251837e90e344ec68a47b788b21eda41ac72d17d239e413447e7824a2dfc65647e58d621cfa3d7c4730b963a82376c1671d56104c8bc44c38c52130a333c2eb050e199a097c3c9025d17c689085570be216643768871106917b60368041211110961ed84250fca1ebc7a185ec8f5f1f9c3f288711e863a723afc5f10dd90dce69c83730ebe1eba7d8cfb120ad3fe6015827b214937b615a8dec9fdf016c13d80929bdb0c0c6f64feb8aa63fa63288fee9fbb0f648ab4e9d8dda17c48a44e099d1e3a7413a8e089f573eac78f4fdb8b961ca42ef84271a012ad65548ab50b222a8a7e4c47b11e3172447844c39f92130a532cbc914ca022c4e84fc7905e176a7dcc5bf0b8e491c86185da9f67059c23c82f8951f0e2c5474faf86ce46ba7d3c391085a47c27c7c37b22093e26366874b108d3dfe2e089b09ee3162c2f04f6b9cf217827b4c1dd2275124e20784928d171a6c3454f598d421bd438d47f38e220b4c3f98d1a9e9f11a40f44f3788fe2452428c28f10a135860178d6083e3076c0f84dd988f23762183c433060d365e21c8d96876300e41d84f3188d24792077c0ef215d37de35d90da93bb12044ee48819bee2202788c5d124a5018e03190c89e1b057c8884ef3895e3f6a6e4c4651b91391e2e48e470bb93b0e76185970b262f1a761ca5f0b222972760ca750b1a30820c8c19124ed3abe23581ea96b71dc46f949578b92172c5ad494b92ae25342c3894a92af162c2c889569b9337240f54b8d81c62e32754c5c90b96271a74fc47316013a6e03c90069cd711cc7e34e6781c64022724c5d30af516de2db850e9c6b01ec26d4e33802e003406c4df98b96498265bc8430bbd108e2118cb71bf204047194dfd957e165c6674df59c9237d46fe81011c69316e5f78c5a9ccb17247504e2d88ca3a8262dce2518b638b272bc5fb09b537d607e80ff1be9393e23581e891e323c42ef4e47a3f62102721c5c908ea3a8271dc5e11cf212626f8c2151be135be6b78a1a9c6f381c75782831d3536960ee8da49c3b3ee424d4e038b92177a6ffc4bb0c22181c38485829bf702e46f9c46503d52fbe5f78f0d09c23c426f8c2190619316e26f8e2897df139c2768f08936f499456349b597de26d41b589b6936b316c4da4de58d1a025a57bc05d1aa12b8657b8ae706b22b8257bc36506a62bda6f1c771108617826f0c1851f5d376e316863107a1285693e8d6f1429375e3808cb49bab))) (q (q (ReplayFast.packedGroup 6 0x3df26f8c0db1e81357635383109197454c4b845c58b821712461ce9f01c64722220c1c5088122e645c88c30d62232a4bdc58b17691e46289879092631fdc7998f2f112923ae4758e3905d638f247ec2e91ab922862e58eaa89230d4424848959a4a445c91448938e5a25ea18bc0c503c9086e2c98d1081f303e4498889306ce228207cc89512720da447e40299e5e1fac18b8724803700a400d848711bd006e45280290436121400d8021090e03e40718e5506ba0d4c482421b8052121448d40298432086c22f8013003600840ed80d90051379610c821b1be2379422f4f8b8d4e37c27bec4871ec1137626e911092630d941b889048b2b022c2ca473d8e7a24c276ac3a91f6a06bc76a4f5383b63d8279cc4f9130b1cc438c48eb85de0bb474648b791d6031445b468187161a02282c6f91e710d26222850486870d244c28342942f008c50b4e239c4e388a687cd0f03f536b63538dac92c710ec4b1468b85c21a2a7a8c1690b1a0be2796c48506f23cb279ec77302113c6e2c685dc9e17175c79d920113b93bfe2e38d109daf16345da4e9f8b96399a71dc0c5212649aa71bc465018a40fc757414d829a495a70ec6a71eba035c92c84fc9c23121c56d4e058e5a1f926f3c72d1bcd1e262c385130bb6430c29746a388ca1e243514df99e66178a6f3c47512291e462e1812d0f213596017827500b6359485c489d817a22726efc27b2075130629d84c1040216f2065c2ed0195005605880470029370e1b28de72499097602b825c921f067c4874da98d6e3f8c8df4d3180ae00ac0474d118b7e17725ffc5cb17fe176a133c65f066a3f641334015802a3cf2681c0151c3933d600a8da8830f00540c3417b802a05ea5eac01520552f3e00a90649533005454c4a63802a3d4a0bac01502e9298600a8efe81db005407640eb802a03aa52fc0151e35277600a8d02910300544404985802a377a42bc01510ad25be00a8d10831b00540c64147802a051a4b4c01524e5258600a8f7c85b7005416d495d802a3f9a30bc0150c2d009e00a80268ebf191c02d861f051600bc3af90b912ba025420991192351257630f904a8ebf191c30f828b1fad168e30d875f217506fe0df856f0a86168a4a9c04d2259250e14e912a92770acc64f492d9b8646822b3c1c50ace425226ec92d1c1a1374705492d89d6139476449278a863b5a48ec06f054e4262487c02f00b2025241dc10f0376010441d48f78c823e4c47b49099f263ed247ac40f04d123ce1ba80a291c713bc5e548d5866634c245fc3e90ff122c615590a48e0f195438348a7808220d603688098376028234cc1130935184623285c11bf207aa303c41d1d3d17fe09281e68b730dc4750430f802a0c3c18680b11f1512ee26b9250879f11641e742f5843e0bd225cc4b909762f3c2c68bcc8977164c2c48bd48973297c531858714c10cfe00a833f0051000e40480031fa9129e008902281cf38dc0738e1104f63a92073c29504fa381200ec5c10bbd005600a8585226d005600e85b9094e3d3400a401d897622c400e8fa1130a25bc39680e7097222fc4b480db24a112ee00e84bb0029129e00e8015094e12ee2cd9136894f1bf4253898512de3e84496895d124e16fc230840f1069129e00e8015097212ec0c285fe803b007447184a712c216e44b7858b12a516e64c2896f1f4200747859027111a1fd439685e0894f258430386110e0e23d44b789530b16229c7d0898508ea25bc39680e709721784420884d1e663c443fe85e31a4a05742dc869902be036c48e890919ea3d44479892706d6129a464c36b093122c600e88e291330834314803d241d1a667d0847512de1cb42a7c365235d00762eb81dd1131005600e8015127625ba00ac96f11aa0052012c3711c75005600e8943130a00548c28952802b0054464847513ba1a6449384611ed6125200ac01d03c622c400a85e11086243c3b88943125e3c7c34c811b0a9d00562c28025002a457489386f902a52fa635390e6921f170445388430ee2493400e9115121d24be2e08be91cf21a8a458c8b1125e04944ae492f9f4224bc6f18f1e9f4300744a14cd1a1e2210a4eec14f0a9d1f9623087e491533ccc79785e31152409a3f2c41d09291e0e4b49019063a391a213c5c9084e346a351c46521c11a6600e88b112861074493461585161a8a00ec01d114d171639487e4803b25bc66886150b8a039c34c83770f06277406b850700391a6630a86989f131204580858d24bd25e642085e08d3325e44718985230e247230ac48703ba185401280150d3121ae1ae847f10d537fe2e0894d8e5225324eec96f0b8a25e446488e30b82261466889dd09021f9448e486d890621b2694c4291f4125562e48d1a929b11fc3f2494b9d4e3bb41908e5e91ab44a44a945c592de33442e288c91a5225ba455c46b195921b621491648bff174c2c145c59f1245642e28dff10da25bc2eb85d30b3e252c2ff85e11156255446a894d108212040b490589f131c9c91c4f7389022c026ffd1371eea13e424d85450e3521b6436896f19a22324694c8a7130a17242e085df10861dc4935890890db07bc7ba8f4d09f221b438d47f388fe1fca675c1d90e2212046754cd192f21ca44c2497f839a07042bf4963890a3dca497c8b10b26257247ac92d130a1c044b0401d803a00a444c48e98862) (ReplayFast.packedGroup 6 0x3f2c3258eec8aef06642bb8e728da741a477645779cbe13dc6a98e451d8a00cc45c8e130f6a15dc27b8e450c5e02647e58d2d0cb23bb476c8ea704fe21e22bbc26f056a3a5c047ce5f00ae13dc722808f0a0f1d4c24ecf910452418203fc0811a5a341c03f41999ce61274039806b00ea3a0c7098ea71a523a5c0cc86d31d690666016810d033e0154006827b22f614840cc8ec5057202643d88653073e3bb4098915f207512767398d890a0e3a5c8ba8ea70da63ad424e82bb0572384c7628199805a1ed427b8e45020215dc0cc8eec893b141c74b8051093a3b8c3698eb51b1245d47538d951db201a489f82e51b663bb46d384f709ea40a47228eeb1c2604043d54da784f209ec6d34db38ca602626d3ce131093429476246d3856a19fa24ecd890a0e3a5c6ca8ed922ea3a9c0288e730da6384c01684e510923ad415a913f0f6245846c48d631d8a12746e74d959f4644ec8bd48498a0e3a5c3698e131b1245d4753827b1ce606b4016805b09ca4142369c051057640a2283ce730a0e3a9c8388eb509ee140c7228ed905d200e48408e13050e040402e8d07055a3b143da88488a0f20fc01e8eb5078e384c13a8039041a18bc6c484b10ca213dc72285091dda36546d384e51dc6354c76284f51dd6188c17782290d0635943cf884f07b61b4c7418507151e13147f085bc9b4f09d483d4d95835634e66a98ec49a5300f475a83c71c2609d4017862f001a01cc03b8e831db2056c77184c920923e747398ef10a42067c0868db291d743ac76c47b5836206ac77184c91ce50f1e03582c1222509c60dd8e72843b0bac775403d878e384c10e8ed91b1200f4767881f1dd2191c30f82710a023bb43628d390f6a397a01ec03d1a72397a01ec03d11d63914030821d1db209c42808eed20761eb47c8905d17a523ae030821d1db209c469491c6878f23ac767802f043a3b641e3856c9abb21f468b44bd897a41746abce4509f63baa69cc21d107f140c76c456d8a06397a1e3c319043a3b641388d3920ba3bac1e3856d1dd10f1e02d82710c8e13b441f8f43078d15b610e856d1db134e602d8d298f3e3d0c81d8d1691d7087476c85031cbe09c427b8e4511d6345e2808eec91d71934823421d8ca201a4138821d1d9e00f431488eb0f5a3e448a6905d1c8a2f4e27c8eea91d740ec69c8eed0a12397a10ec65100d209c41a7821d09ea13dc7758e4511d608a401a83730f3e397c7a1903b179b14247764bc79d9e43ac4008d34878f00bc30f87510f3e214c0498fc106d219ba0d1c6b71cbd02a6322826f04ee0a0474b8ec500862184054911f1dd63bc47418523215a448440781a31ef239cc73f83c71c8a0c0c88e4b639f8a3fa241dce731076215255cc1ad034e39cc00a8e828b87170c096852e951f3e7429a85bc92e300c482f496b8ad2167a4aac03109d646b249fc04322a124e6329867a90f30c8483688791a5d24c605482b7215d247e798882f1dad246e2328e90922f11943fb87f91e661dc42f181a303d1244e2f08e791f5d243614b918a8dc7019437145058b361412303c4610c0d17fe2e185fe920b139471348e5852e41da3dbc4530f6d237e02d8ff891b7104c54748d78e522552468c05b1bbd232e2418d28918b0aac84b48b9858219fa38ad2011eed113e24487148897112c22748b78aa6355a459c5d316c522962458ab88dc70a04371489d848e3c32449c45b1b4d0df6246837c8f9f00d46ca4235887208d23e3c4b913a5190e5f1872917cd12e625c87270b8248e456f44b98f8e16fc25c85d317a6170456c81db0c8606747618bc7014e17840458841233e3c4225cc5bf0f8e190c0ce8bcd097205a42f088411e6648b45e947c78b822b7c0ed913b0c86067464185a5014e433c5e546e183b644ea1c2cf5d0d4e035c808918f0709190e2df8bd114ce17040f78ade8c27050c808460f88e6153a304c353118517168bf85dc87bf24c46d7431d82be0e2c3e742199a4a0c7491440f9806a190c7e040d980ca40ec77690331dcd004e00988a48043103c1c587c680373d6c75340138026006c91c4013804208240098939118a17144b5801301f2086430880d8843317144b5801301f2086410a80b9018a1ebc1ef45c5802624fa1efcd5d11a1036645988e50b8211944ba402192d6004c07c8893003621ec6e0401b8e62004e0098f53090a246c71c80131ea6006c24286e10c1e182435f8f750172085c0108e9f01c61e647298e5d0ede0c6c08340218c1e182424286bf11ca236c358872906ba3ac42508eee80371214370860f0c121afc30086131226235c44e83df12e2038c250835d0d6239a2009c5c51172006c1bc8013004203642428f610c12180410b82151ad2345c45b86791b8d22e624283771bc9171671c860f0c12180430985c51226235c44e83df08fa1c9c46545c59c723d0423688df1172239446d85c5116522e671c8f4108da237c30786090d7e1b8410b8e9f01c61e547298e5d0ee222e418d926b22963984482872910f62432482c87b1209237e48f89170e52237a7a0ce390dc2183c30482171ec21afc48d8e659ad634cc1908d8290d717244354e5588ca3eaa4a2c35d118524e639380bd112725144498938928b1cbc394894492eb11d44ba49818b823c924bac72d1cc9237e4ba88df1302454c48d40f9869e3e2c07c4e3983ba)) (q (ReplayFast.packedGroup 6 0x1d403c8e4505f6139c72f8e8304ce03ec0cf86d2816300240258ea700063ad415281011c260324774828f0162032a080c045039a4542058c0031d6a012c75382a5001239cc0588ef11f9e384c0808507121e42d47418e5f1c962352080c0031d6a03247748e7303fe12743bf40b180063ad40258ea7054a00240648ee91ce60ec43cf877d016204040ffc2a509ce3b6485f908b1a2a41d474140b19ce60ec47c888550192443c774404b81923ba473980b11d2e09dc0ff82ed1c2608940258e45060e3bc41d8879f0f4e1d5c85a8e5f21d620fa183c225009639140588e9701923ba413b81ff05da384c0048e731b12141c48785671d0508960588e9703fe0bb47098009044a3bc431c85411f39089602d80c91dd209dc73983b10f3e089447542ed8012000c8278eb483ff02c474b800900063ad40ff829381923ba402d84e71db2089627a8eeb044a0bbc065422581923ba413b8e730072091c3f4879f1e86093c2808503129502c600480031d6a03247748d89056202c48bd853520fe384c27391771db102c60018eb50012032477480b1050607fe8278e128163000c75a80510c7a0ac41208d890486373c6d18e451b6a3bc400480c91dd239cc0588101a0fe384a058c61b00b600cc338825110a6216c1ec8f430eae093c04a90b5062a06740cf8e5f1d0607fc2ba400980063ad40648ee91ce6362477180091c2613bc0588ed902023b1403e82251d2e01446da89431de23a9c30d8283214108960648ee900063ad40588ed902023b1403e8ee30012384c2778e730c3e0a3c11290a11d4d08960648ee90012384c14780031d6a02c476c81011d8a39cc77181ad09de42fc15281d114b901f632386411d4e3bb403e82a5206904060588ed901923ba477180091c2613bc0018eb51ce60a5c0808e970ebe3e6476a8ea70c820f6477683351ef504060648ee91dc60024709829701623b6427780031d6a39cc6c489431d4e191c6a2875710b6410483040b19ce63b8c0048e1301923ba4277805d01623b1414b90b7211102c60648ee90c8a39cc77180091c2606b4277802d00063ad46c480b11d2e01446da8ef10c36149c442912305063a0c75380791b2502c60d6885080133b8c0048e97044a3b640648ee90c8a02c430f80031d6a39cc08082931d8a0bb4409885b0ce209dc75386751dda20e483042ed81923ba43228045215a447c7414293851a3e62080c26f057a0402112cee300123a5c73980c91dd2000c75a8045016201c428080a31dda09bc15e864102033e6476240b1808a000c75a80c91dd239cc2718ed900e213d42808eeb01463bb413782bd1d8a23dc7da40099dc6000c75a80c91dd20024271806280133b8c0018eb50012018e49d8ed88013032477486450c7a000c75a82b31b4639140228e73205240f40518e5f1d4e01b410780631d05000e1768ed901923ba40018ee309c600242a98101044a3a5c31e8e7322f602c429089311d8a0a4c0d78bcb0b320a844198b631d4d000e0018e5f0202089474b805101923ba41838e72801304041128e9700a2000c72f80c91dd239cc00483079f9e3bc481482b70542453c7628ea710ce3a0a05ac26f05262122055cff11d4d00261768ed901923ba477184e30c8a04041128e970c7a014410a80031cbe39cc6c4917b0a4202c42a689311d8a0a4c0d7908f1d062f2c1508ea700d2002477680b51a263c9c0358aa5165231d408f812906820c541ff83bd192602ac18380268683286c62584c106b23e3c65440b5a2f62f2c1cf822f07863ec405a845f07b20d0426040b1844a3a5c8bd852105da3b640648ee91dc6138c0018e5f020201ac31e80511ce6146429d8f9b1de202c430d8e4503e60eb415b911f04860294741839f033a17c21d6cee91de23b1414983ad17962ca463a822f1436031460a41018006397c41f8e1301923ba4739802d09ea0404775437381923ba430c906082031f4408080ca85db000c2b642258006397c0648e7300723ba414483731f22215427a8eeb0d9208941768ed8844b3bac774850d04490dce14484bc85db187c322866c81f33474771400380063a5c0648ee91ce600e407c42879dda06662808ed881f30a2407c8e4509f606647758ed920ba3e4442a8501044b44c477640f98512187c07e80ad05d203e20ccc6450512187c27d8eeb0d9223e482e40039ce6000c01980cb89ee3912001c0031c2640f40648ee91d4e1adc3d6875d09ea13dc7758e4501fa02b406540038c7a01440648ee91ce6362407f8295033206ac0cf81ad1d8a3a0c77180031d4e1adc3d987571fde139c54784ff1db1000e1f8829f230201e413290631db20c5431f84e70005066614a8da91d4e03fc6c4917b10e23b643e89060819339cc6c481991cbe15dc75a82ed1db2207c709802d01fe0324753803d04f63a5c0288d9522f601ec2908e83033e04346c086491d8a1d4c15c877721821ec2064cd89103e384c07f802d00ae01f439b8d9500963a5c722828705d202b406480e9062a2e8c1568ec50f6a350c3d091be819302b401687650ece1d747c88755019208940918d3085db15dc75a81991cbe39cc27b8e4500660bb475384f71c8a02b407e862f09ea3bac065875b0ec221943d3864b1dda3f2c13782a304523a5a176c4f71c8a02b407e862f0ca213d477582ed01960dcc3ad826f10ca) (q (ReplayFast.packedGroup 6 0xe476c869f1d4e254c151807500fd00e600180091dd213240178e9722e202040af81d31dc63b140d8862f009e36246ca873721463e7400c8ea71de2148413f8425073e344c7938152805f000c0048ee909923b8c317804f1b1200e476c8f9d0a7a012c74181a70a1600ba025c657227638d2017c003009e002477480391db21cdc7538275005e023a01cc0091dd200e413782751a0e3a9a01cc00300123ba42648ee309ca0174265802f00723a0c2aa81a7099d00e60258ea70006002477484c91dc60214762803921463bc2025c00300123ba42648ee309ca00bc317804f1b12056c3288e8309ee13d47228f9d1dd6403c311822905de20143cf8d651a7e06747a183d901f634bc72f8315040215d201cc627005e35841d5828b233100d674180151cbd0026001804f21463bc430d8009007200d4709804b1d2e00bc8b38f9110aa01f49028eeb22623bb4052901503310296273819880fb012c74b80390006428c7788009006a384c01791671f2221543d28875075614842a185a309de3b8a025c0351c26012c10b800321463bc401c80090c36013c6c4917b0a42150c4388ee31db213bc0d88645224222145528e83005604e40a480791c8a009c0688d12806b012c001804f00de00d474b863d22f60a841218149014900d603e8ee3009600e4004800321463bc430d8d89019200d47c8885510d221c476c40358006428c77883ab22ce089c01a8e4523de13ec10e8eb48193000c8518ef100720eac02580090c36013c9028eeb019208a41138e4505d647bc75a40c98006013c9028eeb00fa3b8c8518ef100123e4442a886922620a1a03ec04b0006428c77880390012186c0278543123a45ec9028eb51d2e3bac36482eb0756089c3d18f9110c6215434985ef0cd9012e00190a31de200e430d8ea70096150c8bd8e9700fa1b8c3af8e831c2606ec064407d8006012c2a1917b1d2e3a9c01c800921463bc403e8e1309ce00bc76c9167037e1e7c7418f4320f901f675380030096150c01c81c901923a0c83e87ad1f2201f2064c04f1f3a1804087806d0202009a03ec0030096150c8bd8e97009e481477580090452032a025cea7000600e4004804f1dc6012c27784e31c263b6403884f50a023bac776913110a63d0c83e88091d05012e01c86650006428c75386471de2002430d804f21761b8c42d8e830eae012c41a8e12809710340018bcb1dc602040d882cb059a001c552917b1c8a05241818d128073002400190a31de2186c762804b1d2e08548bd80390a42150c15882b7053e3b8c75a8e131d4e13bc02d91a910fa214c42c885b1dda3d0c41b87570d6e237c72f8e450a1a005455c85550b31012e76280090006428c778861b009e012c03e80c91d4e0a941558eb51c2600bc0aa8543240a3bac82e86c905d61e8c7c8886310aa1a4c2f7866e82ab012c1558e13005e0a9475a807d0006362477181551d0601640d38d5f0cce355a0aac217009e043c69181bd00f20fc40cb80270baa403c080c04f03e23e7a064cec500fa012c004800321463bc430d8d871b16191c01e8eb5057a384c017805b01923b8c8d4825110aa214c42d8f911e861d5c3f4822b049e02541d383af08ee0b4c0d3910a8193012c01e8eb5057a384c02d864700fa0024001804f1b12072c2a192051dd6032427b810f1c8a25ac7418229100a3b6486d879e80fb012c0018d8900fa3a9c01e8eb5057a384c27784e71dc63b640e5854312d501f66c482ab02aa384a025cd890096384c03e8ea70202055627784e71dc602c476c410180122f2a03ec04b1c2600bc004800321463bc430d805b00fa06740e58ee309de40b48d4407d8096384c004807d11c63b8a03ec07d0096384c001804f1b12150c7ce85fb0202139c76c856909b50406001804f0a864814775804b1c26016c32380091b12297406484f71c8a25ac1148ed90f3e436c0878e8280fb012c70980090006006403e8ed900f63a0c08080c91dc5040627781a714b90326027854302aa13dc7ba407d8032016c323802f0012000c8518ef10c36139c52e807d1cbe01cc74181a721b63b8c3cf91a7124d01f64e680fb0195012e00181c7014d0026001826f00123b1401c8e97051e09dc70988c51d4d00e631e9078801309bc001804f052e0a341408e131d2e3a9c49f863d22f60524121400381923ba40018eb50012012c762803904de0a5c14682811c263a5c75380451f9e24fc31e917b0482090c03788f31f4e372a01cc0391db201f4741837300963b140018eb501923ba473981011de224344338e131d4e0114437410180723b640258ec5001203247748e731f9e1504709917b09ce42246b38e9680fb0dcc0258ec501923ba473980391db200244868e13008a453a01cc0091b1200e474b917b0a6a45da01cc00900963b140018eb501923ba47398039051a01f470980451f9e3bc48a78e8310ce068475391c10cc60a9c7ee407d80fa012c76280c91dd2040475382930ebd04060048d89016343f42b28d1480fb012c762800900063ad40648ee91ce6362432286470c823b647538eed1286347468a8675066a3a5c74185531c263dec7da8059033e04341ec84d08097000c75a80c91dd2012c028c64500fa3b62025c00900063ad40648ee91ce636240258ea7054a040470980b1005a3a5c028863d1286364c6d182411db2) (ReplayFast.packedGroup 6 0xf647908ee31a7609c40504007800a3a5c021821500063ba432380011d9e1874003866f10aa214c7bc8f431cfe39140048ed91a6e0acc15b8eb51d8a1adc83e8e5f1d0600548a78e730ffe3b8a004c0011d9e000c77486470c3a43b4003c0051d2e010c0018ee900023b3c3648eb5056624ec0538ed90146001c7bc8e7f1c8a0c0c7198f4d0479001e034880f216500160028ed900063ba413b800710a63d0c12385010a06397c0308038800f000c774800121d23b3a002c001178d000e33f80051c26000c0158ea6800b000c75380011d9e001c762800509c23b646a98eb5007a3a5c3188d9c800b001c76280031d4e00047678009000a00d473980471d2e18c415c8fca808f016c3148275125900d60028009000e3b140018ea722e23a5c01e8eb5057e011c01a90f71dd5011e15f8690806b00f475a827500023b3c314858500b600c46c48ef10a4634ac4aa8d3d1002202c0ce81a705ca0bbc7a187471d063914115810f008e0e7c0ac8381062a0ce419785490496117c28b83d92369001600480071d8a000c753805b00023b3c0028eeb0c42017475a8035009645c4300862d1d2e3bc413a85231a56255469e8801034e0bbc7a18e831c8a005401c405d8012001c76280031d4e016c0008ecf04f600f44968e9722e239ca025ceed000a3bac34180011d9e18840018ea70c9a00240038ec500b600c410784af1b0e362c01a91711d2e09d40258ef10a4634ac4aa8d3d1002202c0d38f43109e1d1c12790b90dae08ac18f83e90fc21a02025c0031d4e001c762803522e23a5c13a82bf000a3bac0008ecf0c42016c02586050cf1012e1e582bf0df614844b8819d0812110a01ac0031d4e00240008ecf000a3bac3108e73234220047e2805b125a09d474b8ded1c8a00c40d6880b0eb2024407d807b1cbd00160048585000e3b140018ea700b600047678031006a09bc13a827b1d2e3ad48b8883d1d3a0c147398e45073e0f2429281ad1de21544693880710161de43ac8005012203145378437070d00d67768009000e3b140018ea700b6000476780351d2e45c4739892d216218943a88ef11e860f244688e9d1d6900d60018ea71dda193400480071d8a016c0008ecf0062362401e86291d6a24b415f8e7309f239146aa8e5f0a06419c76c815b1d0606f401a82e522663f0201ac07307020c5419b824f08be1ecc1f688131fd500260038ec500063a9c0048e97007a354c75a400980123a0c0038ec500063a9c02d80011d9e00c48b882b91ce6067c0258eb504f602543a987511ef23d0c69388d11de23bb409790f71c8a200c7754009800e3b1477180031d4e002401a8e970c620ae40258eb511a23f2c776404b800e34e201ac0031d4e41cc76c80071d8a07140008ecf006200f431482751d6a415c15f83d9087e0e7c89a40099dc641cc76c80031f9a3a9a003c0031d4e016c0008ecf006209fc00480070f661d5c4098d63012a3b8c0d28e8320e60172004c0091d2e0004767803100063a9c27084eb1db23b8c32b90730a0619ec7418eb51b02397a003c0071db2000c753827f00b600d42808038806b20fc003c0091d2e08540018ea704fe016c0008ecf0062207469790571d060c541ec8035102a1d640038095012639cc0ce804d021e012c07685748097002474b80031d4e09fc02d8e5f007203fc49c8eb4806b000c0554009801200d43a98f79009501ee281805d9fe23b62025c0011a6a3b3a01ccea71dda252c8b1403580063a9c02d80011d9e002430a8e7304fe00c46b190d51dc63a0c8398ed900063a9c0008ecf0c5244cc1159167073e3bc48b5854524d900260018ea704fe016c0008ecf006213842758ed91dc6195c83985031d0645ac1ed8ef122ce1e7c7a1824b0a02252a001c0011d9e196433f826f055e0a8c15482ad1c263a5c75a8ec50062000c27084eb1db23b8c83985031d06397c0d291bf0ea63e448b3916b1de1000e0018e7300023b3c33f82a31d2e18a41578e13055a3b141548eb504de085c0048ed900ba1f3c72280350ea63e4401c403580023b3c018825d21aa00d201cc0011d9e19fc1518e970c520aa475a82af1c26002476c805d0f9e391401882ad1d8a0a145e9400980023b3c33f82a31d2e00243a9802f9ef234d2004c0011d9e19fc1578e1300620aa475a826f04ba15b2001c0011d9e19fc1578e1300620ab476282a91d6a0a8c74b826f0356000c3d38757237e397c41f800789c24222001c28b0be500060008e1300123ba400190811d4d000e00180091dd2132477180011c26001c76c824700d2194401785ed1d06155401c8eb5078e212c4a580a7038e1354762881507b6094a01cc0070006002477484c91dc60004709802f0bda15542bf8e83007a3a5c8b88ec504f22272017c0091dd20004709802b85820aec75a803d1d2d001e0008e131b12207c0048ee8800336240048ee9005e3a5c01c8e8300023b6403d8d948003000c0048ee9005e3a5c8b88ec51b12013c01c8e831ab23a9c13f810f09923b8c0d8821509ca000472f8073002a391401580071fa61d442a98f4320ae0f640cd8201201e45ea000c02f1d2e00247748d890006013c01c8e831ab23a9c2648ee309ca45c4762827f03620b0c776865300023ad415a809880030b2407f80010f6500e600180091dd21324771802f1d2e45c47628d8902be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee09a807a82eb485424d415b8e161c04000415581b220ac2b041538ba2120458085890f2e1d24097414792b2053c492412f896a12c40b48560821f022420f81b8820314c42d5853281ff17843b9927081f3439c37c8f5481df11d438882d308c61cf2076c48904aa0d141ef8459081a2f72075cf331e5e086206cc4b3096a206201cc48924790016378803900ca0012065ceb91d7e137c75d40c98192104c20b8c6c81932a2c2078a9c816b120c1bc8cfd2482095422c86fd0e3e0d12058c5df0b92172c5ce40ad8bbe17842e48daa8157175c02d81db0d3216f2054c46312e9029650b8c728133026471082751df50266139827f1c2d02562298f628127450438d40918122024c51f812d1541024e0918127164902465848a87024a31c2009c0131e1500560098014811f004c18740858026340a03fc01319e901f6009818680f7004c0bd406f80262f52034c013179d019e00988a480cb004c54c40638026298a030c01302e901760098a6080b7004c0764059802603aa028c01313b9012e009896e808f004c0c640438026051a01ec01312d100e60098960806b004c30b40278026009a018c46112e900be23f8f3e80570b4c7fe401b9e5e3ccc2e881fb24063402004c2331b79001e68c804d0aa1001612b83b88007017c056873a8003000476780031dd2001426f84ed09d23b647098ee3001200ac75a80071276006a015c00900063ba40008ecf000a13b470984df1db201c427480351dc500260018ee900023b3c00284ed1c26137c76c85011dda00f430e80091d2e24ec75a86c510ba000c77480011d9e00142768e1309be3b640048e9712763ad428084e91dc600bc2b78e8301b200aa017c0031dd20004767800509be3b6468a8ea70a06068a004c02f1d8a00140008ecf00063ba426f8ed9007a13a477184ed1c26362400481c303923a0c7398fb50f3e3d0c8a480b11d4d00260178ec5000a000476780031dd2137c76c803d09da384c03884e91dc6462472280091d6a001c753908d014239cc0088fb50f3e3d0c8a48e830ade140c817400980063ba40008ecf000a137c76c85011dda18743628008805f000c77480011d9e00142768e1309be3b642808eed00e213a4771861d039a41348c48eb51c8a1b148f68e970013453417487a30fa636fc2b6400580023b3c0018ee90c3a00147098031005e0a5414b8eb51d8a002401c866b10aa3de426940399b1209bc0018ee9052a3ad414b8ec505063a9c1478e9700723bac36386c11dea3bb419a91fd06fe0fac1f78f48807318dc1828dc5047e003c00683bb04d63e3430182e31fb20992017c04700023b3c0028e130062216c3ab88531e86014476c804b0086362401785030a02356c01c405180023b3c0028e1300062bdc774404b9d8a000476780051c26000c774804710a6216c6a78f431db21d5c4728e830a02140c72f80570c1600e40d880f8808f000476780031dd2187480a8671007a3b62021c5031d6a097472f403d80063ba43208d16805f016c02c8ea7217e3a0a004c00300a23ba2002c005005e2f2a002c02f00063ba40048ed90c8a001475380011d9e0a841558e971d8a00f48068f99107500f6741806700063ba40008d511d9d00be0018ee904de00bc74b828d1d8a00f483f8ee2807b001475380031dd200bc74b828d1d8a231473982891d6a002476c864500023b3c3ff88011f8a42b474181c10e7100be002802ba07a3a9a004c0051d4e01bc0018ee900123ad4015802f006b0a2405a80431d2d00be0028ea7005e40f474b402f80560014753806f006a42647398ba3211634542b780091d6a00bc722803f11623b148a28bb8806b002475a80051d4e0a8474b82ab1d8a00ac03780031dd2000476785011dda423485389091ce500be00180351dd100ae0048eb5000a3a9c0018ee900560a8474b802f1c8a00d66a08d16805f3b8c0008ecf005609bc0028ea705423a5c1558ec5227239cc0048eb521fa3454037802f03764622017c0011d9e3b8c1508e9705563b148de8ef104de15f428d8035005e215201ac0031dd2000476790a70ce63bb436488571dd500ae0048eb51dc600ac00290bd1d4d00ae0018ee900023b3c01f8041008639147398e970a4a23f2004c0051d4e34542a9866321fa01bc10b80011d9e000c774861d054e47bc86b908b1746397c1ec80ef000e3b8c0048e730ffe202c3a3802b00863a5c7da8ec521b23a0c02f8ef2805701bc10b911b004e06141cb8118801301042f68027022615f2003d1ef054e2e8c077833121160f6433190d71cbe34542a9806f042e000c774891d0ade39cc741810d00be413c7628da103420e5c0b980270efe010c7c88fb51d2d00160018ee9000a3a5c003827d1d6a018c0008ecf000a3a5c0018ee9000e09f475a88611dd600247228e7f10023f14137804305023b1488f8e830c8e42b48278ee28013000c774800705023b1413e8eb504de00047678d37209e3b640548ee2800f001474b80071dd6218475a80091db200ac81b8e5e8057001c77580031dd20004767861d000a3a5c4308eb500123b644088bcc8013001474b80071dd6218475a802b0012397a015c0011d9e000c774861d00c23572004c071000a3a5c0038eeb10c23ad402180031dd2191c0008ecf0c3a1434776887d214e0c6c032885510a63a0c7bc8f43049a) (ReplayFast.packedGroup 6 0x2acc24287270172339c04c8219094608547fd821681331da4420810b0bbe022425c4085890a126c0ed808523c60e442148fed04be1684111926924224374751918f02be347c37e809920422f6a114c11b04522dbc5c882a70bc2177c11184b9029e2acc0448c7f19ce326c20f87c084eb02a4793849b1eea289c13a837914a61c2c114800104f630841b48215019e37347ac80050e3509d67938f7501720a1c5138277013e33820accce104ea0a9200cc019001a0562153c841108e3ccc3b7810b15663aac0448bbc854b02e404fcb911186315a020c041013d0a8e671872919cd0a861fd810e85173a7c6928c58851317844208f3320a63a7c62c42879c2202a2133d24506121c6a111cc7b19c1088612a84331245083e63d81c682ab02e40aa406f8442088c037413f841e2e4a03dc49b027e01ec7ba423383e21dc46fd400b8f02002a054cce1144e44541338cb505360a1c14482a10466339459c85c1015108ce1048463046646bc3fc877124d62cf41458afc85432bac61184650b82390a14dc73124710a5e09381b4852b022c70f428785120a1a149c089083e06da147cc7b0b423c1a145c5c903890a26397872d19c90a1e5c887af16750a1606a81f084d7405c737426784d6099a141cc5706ba09ee67291e7193109e613c8ba706d22f5a13cc36f06c2307a13bc27718aa0da45f6427786ba0d4c60f427584ea2ec41b78c5484eb0d741ab8bd684e30ff436f870c84d70d941b48cb284cf302c1b88c1e84cb11a40f5425d86f62aba119c4750465094e21d8380840b0ddc7e840ab8fda0932037c24b049901461cd80ab040a01bc7ba400380a2000a128c0511131093e028874480170144005424d80a217e2125c0510e810426045810884870b4c1a982f68483022c085423388e23162115c365015108a664b870b0d2a0002113cf7524f63fec067807d00b108962e485df10861dc4113894d0449089e63e8f311671089657e8f311861087610e8e9881fb18443d780fd17ed08762518e8e84333cbc68086fd1e6648b40af840704be414c1cb80d2842f3ccc7978263112a0b7c9118026842b31ec2d08eac841f2db44a68b8e82bb12040ec871102ba038c1698d470dfa2cfa100d183004d03364368e9b119501ee066807a83ff0d3c1d941f19eba1a9c2de86db09fa3ea431c8f9d0022147a0e3c5a11dc9071623a835b1e56346a037c0cf00dd070e1ad81c188e23a820dfc4810e2207647998f2f07c61faa003c23d23b6001a0ddc2d9070a0dd46d641478dfa057c43640d981b21fea028c98312da17240a380510b8212d42599279196d051e4c1814712d9067e28a84ac833311940b885cf1a1d01de2cd804280a301444b640219eae0082028c8c700a2067c03b8051033e06640cf84af0962013c24d8f751d9204d426c80d2836319540bac1a30cf1013e027925902ea07ca0d6c0d31ee906ae0ed85bd0a3a146c26b84d90096496406981f309fa050431986fa81a7033c0698026834718b4315871a833f01440f788af0b2e254203bc077115d06664af858712b501de2c9895a805f0b4c017405180a201dc4af40d98fea040203bc98312da231c06c801511c2076c89d8077028f1ca44bb40778e2201dc0a340d9930625b42e488c7033e046c4a0872d01b2076c89d889b1c3a0662027c04f2146481438d419f8936231a0ccc90108c611d439683651ed6125a06cc4af096a03620c3c5150df2439c0a7910d1b6d05d627d871a82ab1a9c7af40158baa43fc2438f750936005472c4147896a12cc0ec85cb2205040639785e080a301444634061890e018202cc48d00b2080a028c051028e1c9c0d185c70e4e1c6425781ef09363dd408d84fb1ae635dc080414780a212bc25a81ef0936046c4b685c701b2256a080c95b095e12d425985bf030d03662df81748037030c00d8255070d01de2df895a80a322bc080816900a222d40b588bb09160a6a028c10102d203644ad88e102d6057c49590df0936014403b8146825f04bc2de41538dca3d720a3c4af09623b242a18ed0820325b42e384b50962158441887850202231c0a98727028e23848aa840d1c99051e0a980d912da231c39384af0936051c38b8933117a151c7654147896212d42e3856110621e1424d811b036a1cbc20e814682a725b425884b50b8e15843a488450bc104be28c805a820312c425a85c70ac220c43ce922d13050366097815301b2230446c8155095e126c7ba811b09f61c6438d87270dca04044108f2f19f624a42458ada82ab14842a984af0b423b2a06cc153035616fc2e687110a42154c2fb84af096a17ac2fa84b3033203640aa88210a5a14ac093819f22061ca438e86e910e6218c34781ad0962167c0d88f131c52011490241b1836238c4717865d001a48120d8c0711cae16020d6c4af0962167c7878f091c4a01c432e41ab8a42154c2cf8d7a834f1cb424a41758a5a430c2ec4153825e233425784b512e6171c2df88e702ea208c42185dd12fa1cbc7088946825f12d425981d90b9e05a409788310e921e740a981fb089a16d42df8972834702f444f4199896a12cc38885cd1035036625a84b101b1055625a84b102a9010e89d851503c2077c021818309b247ca021c043004e13142a541978ab2340206cc0d92319056e1ec815a831b1c2c0004187904a14b20bdc0710141)) (q (ReplayFast.packedGroup 6 0x43fc21180a38172174c88a867f01aa034427b82a7004e136415680a301ce432c03c8483220a49dc1f984a481472f245d7894516a101c62e084b9158100ee00f9115007601c4039d1b71a16029a038c03b0a12036c88a85d3003e19fc251834f0e4e1a9c7ae8057203a01c468580771a1201cc7a3858505d613f2038c67f190609d492e8a650172394485584fc807744542e984a109460d3c393801f0076020405380770d4e3d7402b808f014621bc7a3811500e20d2c27e9043200a02e437d822d1bc21614822857e807744542e9801f0cfe128c01d80771eba015c153901d011e02dc7a384d9055a2f2a047c6a701aa0aa40a28d9880e71a9c2e981d303aa04540a282a8807744542e9801f0cfe128c17286a71eba0a9c02b901d0076169c8438521227615046a48d711ad235d41d484c280af1a9c18184fd21c6439c0bf403b8cfe320c6be8e0f1d7a396c76d8edd2276015c53280fb0d82390476f83031f0213dc2808e931ce23b2c26e8614803f00ec039808f222a0dec25284870906115c22a845323ee007c035811d8d4e475200fc01f1a12174c08e81cf1166468a047c0730ba644541bd803b094a120c22b845508a647dc136808f02f2026e04d82a7016d05e62e980a100e249dc822850e811f08c48b64073a22a0dec01d84a5090e05e4684801f00e61a9c0474179a22a0dec01d84a508aa114c8fb8483090e115c136806d23fe02740bc80b684db174c21184f922760afc7ae411d850249dc13682cd0caa0472140cf7b023a195c166411d859a0af41624091859a0b143188fbc8077024428a9115093e0dec13785d31e4e16f415381e108ba025c08e84f71aea0c2c34686211fea009c1868d4909b20a7c15c803b1a1a35e46b58d7f0c1a19447b740918122445421d85a6811f0b6c0474091a22a02441bd843b0a2a44ec22e811d09ee0c2c835854a8123445421d84351e4e055c24f837b0622140c15581890b5a0a0404884dd09ea45ec27b8312850339c41408e6c8313174c72c818900b50c462e99115086a10ec1bd8fbb06223d7415485fd24da028435f834a8623434c2118c6b050230ec05c88c306210a06635832e84fb3b6c751827d1d5909ce1e2827305021012139ce9504e63a9213fcebd1c1e09fc75143418b760c3a19cc59319850cde76d82811d450cc60ef87a8865f0c441ae8ab4863f0d5c461431b8b961e4c74f431194fa164453d43078ba60c1c22f430f874a117a184c2fb23390c1e1d285790afa13647c142ff8716048c61242a1824e164c15085da85df33043948cbc85db1cb43978cee85d702e492e42e9854e0172165c37112e90b26594859116650b0e1ac889081fb170407e42c18b8216fc58d42bf861a18ec8f442b599160ad466f42bd8c6219da15dca21056f0b3c4d842b5859e2d22159c7310561010e2cd85d300850ac66c7913a822b05e40c1811505b622b2157c9ed143a253450c42ad855a0abc26f916e855f3b4c2768e0c855b3b2476684e71c150aae2e982a981aa1a9c7ae84fd21c6131c18886fb08ba3eda153c1df23350a962d382a4838711940e142a582ae28541468e70816f02dc0688026851b17944d68995024627ea145c5cb165d0a2634e85fd0e3509ee1ac83711505032613d80c9191d0a1e54282838b26314213dc0c91522107463340b7816e009a13bc4751c0909d679e85e084cf096c549840f1519096e20b841d18d108b62f08773021502de16d80b684530dac20a422588c223d208ac1830229085e55f81818b26337a0b9c5d31c92493c2bc41598bbe067c4204119883a164c2e2406980d2114c08c413f89b215fa08ac179004d04462088a668183026443d409f8b961d3c74f409999c2289c042872701322cec61092630b92339a04ccce1015202641bb809f23b20b641ff80ad885e0c9a04fc09905b202a41ff8377090a1c9c042809f0d4e2a0204fc2d902b2077408a845e813302a4513808519c202640b98f8f1676339c2e485c10862120c1ec819d0e4e027c2ef81111cc604fa04fd17d213e0e445b7809f027d02663938173090602648ec842906f602b204cc099167502b659d85c10e4e0e440568b6f027e1a9c873809e815b0e441cf834f0b820b9439381dd1b4a0bf417f82fb21ce0f3c2d0822302363b747498ebd1c82188c06080ad045a210c42387a30ee21d2c43181e90bce1a5c22286830e7e1b3c1468bda82e71c2c59d85c1000209ec62b894d19cd05665b782d9167617043538f5f0172177c2e0884110861dc45c881eb04c611a464041159eba464c08a8c348223170442088431e661dc41458e9f01be03744888c59186248b47a7810d02e604a4005409f8bbe0a2442090531b5502662e08ce7044a2ac44a68a7e810b48e40548287010a3d347ba8f270132120c218809f1eda49ec133849b026a2e440698727030248443dc825f08b20e6437e90cd069a036c0358d4704162f6a04fc08501520264882843109063dd493d8f4d1e4e099c24d81350702034c04d818104b6100420382cb07321c1a04ccf27015202141438a271eea02e404c8b911842126c7ba8f6d090a1c9c08d8f4d03b629c4372811108be0b4463f8ce719362f64233838b037e10448d540998e1633840008283013d021691c8ce1050e02a45b78a2709363dd405c872704ea3c9c13c822902b249ec5c880cf010a) (ReplayFast.packedGroup 6 0x221a194cced0e160ca400043df8ba60a9a1eec5bd0a3601921edc58f19910f4e086812b00050f3e3e6901284c31a2c130803c8093486c024434388b20e541a143cb8e26259a1e4c137028a009a1e3c3d70e263662109c21104261faa1e2c70115210f0e4ca836514dd028e2ea80a285eb0d847f282f4877b28cc20d8a3881d711d43c3877101d640e21d9c471081e0e2c45f83b281df0d44207838b01dd0eee2078a3a86b7316c5f78e2284f70d6c53c827b13190d6e1ad835d132505ae2c685c908f61c040b585ab12290ee637c926886f71fd4506416b99f605ac1bd43b388c611c4248432f865e2d221d8c16909022ffa1d7c5c71e350eb60128ca4874f01dc365438588e21f920a7c5dd10823ccc11d8c8e81f30e440a78db71ffe10ac07c42698b4239da12dc25b070a12641348365180d06be16f81ae874b1684740439b883a00921c2c46308c22ff21bfc45907a5071e3988fad038d004e2458012811305ac044437d824e0a921bdc7010ac50dd667d8a0886e7375c6474363a4f6400424d434d89023d420dbccfb16f506a62df85c4834311942e085cb08e606a42ee85c503420be20cfc19f0fed02260448419036d0d161b186ea852f104c14b40b5885e02d2157cc2f0e5230aa0fcc2552482100c0af81f90f6d06be2448fec835311940d782af1b5e1e1c0d48df8835f3c7c23282af035e36ba177c2ed05dd0cfe5ac821f16cd0ce624d81db09060afc1988c28865f1ca45a2431998c21ca463243138ee20ad2188c1d70f1e4932187c47f0e221f62186cde324990c2e2e49262861322f4772430794ea164c60d430394ae165c5c342ff970a165c52a418983122a1217dcab50b2e0ce2175c5d31e210ba64a68b9a85bb0d4c1ae8c2c82f731ac0bd41a1834233420d3c475034d00963978024838b1cac0e2419988f20662157c5c1122d026e2e382ae80ef01dc04d409186b202420bfc17f21090b6e23482fe84431224110411188260442015c35500550b362c38efe857f120c7f6415b8aa6056a15ec72910d50ae6396892e8183007c06042af8b7e1e22155c4731a1d0aa62e488a8854b16347dc429f88d638ea144c5c10bb50a06238847513e909f62e084650b8909161b68d9a82f7426c552411d8ffa032a08ac72f18c1039e2c98b32816f170405b40cb88e20d448d740b7997a253466040ad817217fa051c0471cb1026e0488c4306d22faa048c35d06a6303a047cea108c6279203bc3710faa0d945f8404d80e605ea024c245009a01240f94073807e47aa036c5d3227647a2035c2a91381007e88a801f016e445400f837705b201ac7f98429086a0df4051406ba22a007c1bb82d907fe02b400f911500d6028c1ff406b8412007a02dcfb31415015e03680e6803f21ec08a85d300ee174c08a806b003e445433f8c41013601cc8658431220a016c02b808f10dd01ce00f8f271efe3d74035809b0cfe174c3939115022a342c13e8de904e632ec7e78073193e015c841850f094a1aa4821888308da024415780011c8e0be406583dd1415026e08e809a84fb128c13e81cd01cd08be2419172822b045443d417f9746431c1f8857e82f328bc3948a2a822b01ac88a811502f22e8c2e990cb0906129486383f124ed05e603580a7003e4454251806b02f2274a02dd0cb24de1284251901d060a0bec62483091fda016c68491470e3505e633f8057203904767938f7e822b01ac00f911513a604742518114823b19fc0538de8822b19fc05380e6813727444e5894d13a902464e189b9129a271a035d11515fe024488a837b013601ac08a84a5090e047208acf27003e445421d84350b5a3da4152409b812244541bd809b00ea1a9c5a1817f23a9026e88a837b01361294162845508ae08bc3538f5d0ba644ec15f409b81223c9c88a837b003e0b9421d8435054a14542e9913b03ba025c6b68cf91ad6193c2ba90c90b0641146c14091a22a0dec529809b01223dec88a837b094a115c928865f1fee05e4117811482f344ec144409b812244541bd801f087610d414f8f27054a1a9c186845d2275024688a837b14a60aac88a837b0ba6129422a830b0122026c87f8178812344541bd82ab0ba60a04048850e855744541bd801f087610d479382a52276117404b8d6d1ad634cc3468319061a27c415c860c822b045470042a993760b3c4ce426d834619da0bcd1ff02f1092e7d28ddd087d08c655f87291575007e00f887a83bf2e6c3948b9c8313165c625417f890e062208ac2dd0d0903ee06f80dd0495016e8658ba307ee0fd402d401fa22a007c07d80b7816e08141bb82d9064e0c2c2e982e8816f0ddc4a7820505b2174c03b82a9064e0a9c12b80b681f7445400f848506ee0b641ff82090d4e44f406a80fb08be028c1cb805d089d028e24286a705b20ddc05180fb8d4e44f406a837705b20c346fb848503be0cfc440805d0d7a253c03f92228147117c89d8db90b4e174c183830f0dbe0fe438484d70af501b68ee8fc280b7432c9289165206a40148ca403b929a2aea00fd115003e01b4039803b0ba6246406a82a700b6028a036d115003e00ec07d80a7220a342c04085d30e4e045428786a9208a25fc252846d123202e46a6806d0afe16142f0822d10823cbc0bf836f06ae2dc49148c6282ff255c3928be506ba2eda08acd37123103ee01d801f222a))) (q (q (ReplayFast.packedGroup 6 0x21b477087030ae64944802868912b9045608a8c448143028488480a101820bb400f81c6814302840c482ed8b1a2a120c4c3a70706154c2d28eac814302a41c183a700c6062475640639ada44ec2d3402b814200ac0318c451a160a0e73181c280c700ac61b82ed00562a1418c8283060e018c79383c781820c1c18c85e11086208c58185c11eba2fa437288ff18a1018e03189f2860f163462b406386320a0c03185e1060b210c3b882fd860a2c0a031c06303850a0e4f981dd0506007c18382fd0b923192183c01516050a0e89d8282860b49ac5f941f1905e49aa031c1f100c50bf69328bf285db00ac0508c4485bb1c2c00082a58e02319a14cc5c113bd081e9318bfa805700ac1038c8b191225342e08b0c852b322c3948c88840f384401580a118d900668008019040d093629f85bc8473229c6fa41178b1a2a7205bd13f041500de2c58ca8805700dc0508117016e08e45178239090e48bc68580991ece10dc51588d71112222c3a487cb0bae398c72c8f3b1412057c06d8701005623bc4f2824d144108e6243922f0e4e3d9c1a78d0b013210dc2e08295053209346d58bb5108e1dbc03085d7028a08e479d8df1078d0a66243922f1a1602642e082950b8e1c9c7b38437070201840a2809d03aa16149328c2e852b25340ad8e63194902de05b8116846749946084117822e342c0ee8233050b01842eb8284849b1be4873830521dd08d62c38b328467121c6858f67070201842eb82351b2e1be444941179e9a2c8201bc037014208cc1268727022e0cba126c0a1006e0bbc119c233049a38445a4424d849a26c414a842b21ce1a3415e8b44852b25345a2424d9c2208ca122c68d057908ce1198b231ba21cc488a8383074e10641474233846626a41fc8b1e846737445ca82330b423c9c3988383074e3c1a119c01f05d907c6243842918be499a0f3c8d71689045e2438f2721f60a641c040af8e4e21ec1574037806e1c9c057872910f61c64615868d02f204161a98404815f1c9c43d87190d1a05e415782dd080900ee2e0803a806f028411980af052a00dc0608a270132308c16e871905a602b6346829e806f08cc12285c1176a210c3b8803708d649ac0f4899b024a288a01bc233048a2ed442187710bae07740828037157a33740568c2c820b279c4cd8a23015b02b40f840378bae07741ae8037153e29dc24381f11eba02e408b903124b900de1ae8bb5108e1dbc42187710bae07742de85111126170401b911503e23d7424385a101720bf408b81e7020a3a1a01bc35d176a211c3a5884310461dc442088290b8e17040eb8c1d121604942ff8cad054a14b401b80bb08921b94881871b049a1a34294424d8c4a144c35786ad0fde1fb442f880110a6093434b84bf0daa1b442af866920190a5611982450bae170437c8fad01322ed44218771052a11ac93581e91426046c24391570e290a5637c8f5d185d091663d86f91f5a3d7404c8ec10b8e0912057c5d70b82075c0ee87110b9211fc14a830718f616f47238f370bba144435986b11086440c3b8882307e61bfc66d8abb024a17fc923852d015e18944a487f087e7030460f4307852a11fc2e086f91eba3b0472386b118550a5623f85c90b82091472392650d6228aa122d26319b108ce2eb81dd015744ec00f85bd0a2202ac6178217048a08cc4cd42458466288c6f188aa8467378c93540ab803e17040eb87110b9211fc1228233060e391c79b85dd22061acc35a86b11086278c53989030ee2208c09285ff0a5e14b405d86d50c4a02aa122c47f0b92170423582451c8e49942ee86b11086287c8bc8996848b0c2c50a4233929a30620e1cc57187a056c63240a1814230dc0508115014227cc050829517e60d9424781c316063d348f184190b4231ec1c187311e0d070e2078c64814302840e1872d191508561c187ba838702840ee85d7038608540288b0c842b27fc2e084651e4a0b0c5fd87f9003e08ca0e1c471151608545868f2719122fec7d787fb0fea070a10ac9ff0b82119479282c317f60fcc3fd41c387e231d2050c48f014234840508215048a007c7a6848f0152171c7bf89b1038628aa122c48f07060e9c12244359efe0fd4748846313410bb61d38418842b02842479115091e175c0ee8383074e3adc9248e5905da374410a42eda276285466a40a181420a56247911482971cc410740a185da052c0504245891e1eea0e0cc191662103c66e414b9e9a070206ccc1b0b223052050c48f05de10d42eb8359091e052c1c184190152171c8f1889318f616841ac8471014216fc60d8cdb01b2032a050ce910bba118c4268a7518561ff478e8025048a30142068bad1bde028414a8c1488331cc420c4435891e0bbc0e0c48f1ba210ac6ea82c30ff21dc40e08422885717042df8b32838317240e044258b8238b2211ccdf169233cc617441b8b7e3a8220cc6e10b4e05ec1c18f06882f24dc2d28ee483830d640e044158e0233ec41688ee881f170439684751c6d10263fa82cc880b0b4c14f440395e633ec57243fd8e5e170423285b887f7288c67d8a0487f30af4346898487ef046c80843f58b82246a1f9c7f5075e03021f8c5970bc10fbe805905287cf05c41f38dd887db0044006819a87b70f6c6704223833a3f7c1114139872e04e441343eb88520e446ed86790cfa195446543e3861e) (ReplayFast.packedGroup 6 0x2eb207cc1e1035d039e80e8de900f2066c83180112285007656f926b13a5005e00e839f002e0b6488a8f5d0d4e0ffc1bb87208157391c48a88fb0db20be2053ca510b16293204bc5c1164101fe56989c7249a2da203ad13b0109015e14e8ab2803b015c17780570e4e1c5c38c868d073e005c03f8fad012e0d3c00e848509523cb46789173081a0efc39380f9065e0b44223845f0fc601d204bc0570e4e0e7c00b91e105dd01fe3938fad015501d611881df17a21f9c0b38bc080af01d402b82b1082d01d602b839f002e3744796807500fe128c1dc845b072244ec04b407f9ba2476403f80978132163414e407580ae37441cf80171e5a007404b84a30772116c1c8913b00e9025e02b8dd1003a476404b8075813206542d28074812f015c03fd0e70d1a025c89d405780ae1cc42d3817b1dc9015e02b85a118f63b94053842907220f6402b8c7b0b420e7c00b8485003a039c1bc83eb079649a46be8ebd1bee3b7403f86f70de646e41078f8d066e1af4196876d02be3a8c76f8e511cb61bf435c902116ad039e8ec80a780ae31ec2d08ee500ae026400e819518f6168403ace810e6a0a7202bc01d073e005c02b85a702f63b9425180750b4e174c1bc84a31afa16f415380e7014e0ccc19a908b0b6d039e2e9902500ba039a053c5a7014e3af47078ea31d0209fc0d28a5a84030ccc12f8200832302dc6f4407586f20e4493486f70de601d419a826080eb0e442428401119615c43828d7d14bd015e144839f002e00747f991d91e5a015c6f5908b00ea174c153819080af0e7c00b8f2d0512092c0bd80f50b4e029c33f80571d5a3b6c76f8e0f0d8a2992125c39f002e0cf47968ff3090a1af435d807f0d1a1a8404b824b00c90a268ec839f002e3cb4144834721164942144c39f002e0a2438d868d0d42025c2e983dc85130e7c00b86f70de601920f8c1f1051107de0fb8842853f316c1ad8bef120a38aa14ec5530e160004117c3c5157d07a623585c103d1083e1c88f8d1dc1064e0c986c30d8a3c520c9cf190d923c5a07cc179065e0a7c15740e79f2e49442de86bd0d76146c03f86a1006903360738a46815b108c517401d873e082400bc0170462005c056818705da00ac066848308520e4452a819310820b3400e820f01f2291a107caa9132a461c55641939e66414c6d8899a819b00ac0c3801714aa2a448c88abe803b171c00e4017802e1c9c056822f0056061c2a98195002e077c0b487270b1a3eb41d24017830e02b4176802b0b1a064c1078be907a6083c2a984290722120c87386f924d21a6c8ab83d1019a196c14e8ee1200e005c62f82e31cca0afa14ec29d23b10f4e5bd816b17390a8e7428e7d094639ea107c58d171616fc1e340ad830e154c17787310159064e23e925f1601061e01582ed004e2e4415181870b82027c5134187810a2cea056cfad041d009e01382ed030e3d3439380af02f21c641698353015a0cba0c4ccdb0b22332a0c3c187004e0bb47a68505031217042df8f7f166a461c5984189803e06245a28a2b0b96399c3ca877124d630aa0c4c09f1882027c2138a2e804f009c0c340ab8462164c10b872919b5018e23e85cb03fa23ec3cd85c10b7e223459a922b1661009e03182ed004e1c9c05781790e320d4c346840500b748e41974027803e174c153805b21ce3eb437c913b0d1a078422d8d850326025c1c084a302a20f4401388612012136467c8d7f1af2186c27384cc80b7174c0bd83d30b7e2e3402d85a71afa02ac4d8405b8ba60a9c7ba80d309b2076c23e85cb171a23ec2ee82f91082057c788818900b50f4e51085cb24be399a02dc05b1335061e176802b030e0f4c7a6804305d3047417443d3803e3d340ef89c716d22b4c2e0926b057b1dc442180b0830f0bb40158187003e0af45b28ac31bfe2da215ecb9b03be27145ce85c9129a0af493185bf0d1a439c564418783be061c5c585bf030e30ec1e3cb9d084e2e6a183ccdf0b22333a08ec5c10b7e2b22031c2ef00c500be358802e811f17042df8b3080c700ac176806301520c1c282811d003e0e9c23e85cb003e0f1c7bf808f14210f1e2e58e67013e3ccc2e085bf05821fdc3078ae8823b007c4e28b81023a2d844c08ac8860f00ac176806302823ce40f9411d823a16445c2411d8bc2213408e8b6680c702a400f83a70706018c1d8830708560f1a1d8cd6d22750c1e054801f074e0c1a031c0a9003e0e0c1d391e31eea02e41d888c300c50f1e04f8063942a018a1d8c0a9003e0e9c8f18307870630ec031c0631d590bb60508c36838f16442ed41478b8211cc2e5884110863ccc3b885e303fa3c7c1e98df2822b172c93140a1814200ac08a8b73028e0c646308f4d160631942e085cb13e63f6c2ef926310822fcc79980c10ab248b20a3c319038e3d3462b8b0318ca46442e08481122a30f40a382f8838f0c647a68505050e172c21b85dd10823ccc6328481122a48b437e815f05d621b47bd8c3d24420f920b6c5cb1e6648842f181fd1b921a8c0b681c6850f17042df8afa822b045488a8215874e08520d4c463035102860508c36838f00cc00140a18056028418c8b730b9627cc54281c71606498c5f9801f078d071e5428c65038e03e40c38c3d02d602120e3cb73150a319424081db050e31442df8fb307620be447d8c3d010a057c0c4c0db057e)) (q (ReplayFast.packedGroup 6 0x17245798b1907662c120a8c20900560544230848f02ba2b8420d415d88c226cc4d185c9038a26ba0a8c47108ea2c120a7ccfb1e5208920a4c1151691051e7318a23140a0f8c1fd41458e621c5c38c81418c6601b2098c40315d504563808b1681f30824015403d82e21052016c017007a07bc08a85c101f20e7c016802b15a1045607c839f005a061c01581150b162e1208ac39f005a00ac07c83c7014103e61cf8017007a07bc84f802d014211f40c385c701f222dc0fd8f330f36210444681150b82079c5a44115873e00b40c385c70bbd03e607c8f7f24be36c207cc47d0b8e154c5c682f9144a05c421380ad82623012031c0cb13c900f61cf802d0056018c01e80171e9a2b4203fc55301f610ac17c8171162d018e1cf802d030e154c01e80171e9a03ec050807f1efe038c031407f873e00b40508187007a005c7a6855301f62e344d8403d8b82078c1cf802d030e154c01580a100fe0e7c01681870aa600f41d383830f5e2b342ce8eac807b02b41cf802d0142005c01e842d0722061c241846b0aa603e46d5910706a6057207cc5c1176a2e344209053145d02b61cf802d014217040c38553015a2e344f2403d8b82078c1cf802d030e154c01580a1007a01fe61982e9176a210c3b8807e807b170423e803d01f2045450440f98b82154c0b882f9022a441a01ec47d0aa602b45c682f902e2276a016c03d0df2005c0a4802d0872054467f90ef06fe114c1ca8393046e03e2099c58b165104c65059263163103e6032805d166d03a62ef85c115e101e60ea81cf0b0a367a01ec0171e9a082403c8b6700f2036403c8af10b9617042ee803d00f20c5407e8c1b120e051a01ec0790b9617042ee8841002e30446178437090a00b41bc803c80f301e4074820915a103a61048079138a0c2c104811d057a01fa047d263142101e603c808f1666118c2df8b4516920d9c4ba40b18b8203f4239816d042206fa02fc0fd0b8211cc2e583671f5e39543fb87f91e661dc42f181fd1d5e017c08680c7017e04c407487630ee9023e03c8f3501fa28aa03cc079166601e400b8b21086e12140168379005a16fc1048017016221045a4803d9e5e3ccc131889505be0b8412c8257007a0f241bf407980f2172c9318a2080f301e42e5926324f901e62e085cb0bba210c3b88e4f02423abc06388411e66499418a8a2f1146025a022c18b162d00b600b802d00f2023c0a48fad21ce1be466383d7189e0f540e690f308a60e4c2a8915b008a0172047c017011e3d34620808f002e00b403c8209062a3dfc4e285cb0bba210c3b88a211362228c4f28a0903d23abc23c8121025603e204bd22d00063492047c0171e9a023c04b85cb0266036207dc235167502b607d8c20812f00b4040820916ce2d645688361018a1dac935408f802e3d340168081012e023c2e585e11082211c40b80ad24ca2b7c5a28b2902822d22056c08f0bc2211c40b88430ee2210404b802d01022eb46158c15015a050633484f109960baa047c209023a023c09bc5e110861dc49268ad0812f005c0168079012e172c09b92650bc221047998cc4826f025c00b802d00f210ac6028c2108f232ba03cc391085a01e204bc02d010208240478097159609e4062822c812f171c04b4133a4c60b2207dc587183503e617c800311f5025e9328ad0811f08245b34079816e485a038c0fb05ad00b600b8071086e00b4282808f1776005c0388437011e284400b8071086e3d3404780790b9608cc590408f80f2172c00b802d1e9a01c4216840d08e6023c2c2809713ca118c24a82ab0ff2057c3b881d102363c7c4d84097802e00b42828f4d085601e407e80171e9a2bc41158b48811f11cc2e5827d011e268421a835f133d023e2e58473002e1414012808f04fa17742e2884d08c61ff45d6822915c901e600b802d0a0a3d340388437081a082408e8140805b005c038842d086e103410480a91e9a00b42c28079012e05247d690e70df2074487985510a9a346431a851907aa066c22981330685025e2c38235159a066464a407995a217040a0402d802e3d3421b80a90b8e10b42068079005a03e4501847902e2025c17c40f98b8e11cc13e8b170b8e05c46ea82aa81cf0eb44d3402d9f5a43cc37c81490a4210dc216819d073e26d47598ead1cda381c220802d1cf60434098874310ee17a203cc5c700f2039c07c82c1029d03e62e38473026e03e424c827d0ff6102458840e7936a04742ee884d0ffa1264073414195a227145c08dc316cd039e5af89b7137901e62e3807901cd04de23985c7047605c479982f905561fdc2df84631192278207cc36b06be276a03ccbc50b8e1f1c23982f90b8a05c403c40e7969e2d4c5a58b4d08de06a203cc463174101c6104801702ce074c0ea8137028a01c405b80790306064483185fb0cb2259480e40718412005c0b381d5028201c40d780b080e301c47bf40b787220c0407c83c880f3066c0738079016d059e10480170b0a06547a681a502ce07842428f67041e19fc80e83cd078249a2107c017039e083c2b5867f1bd20cd4199832b1919083e1f680e71b7644fc82d820a83c30e1c3988e151d8e0a4475b416792ae059c68881af90861dc400e41a58a0a052487386f9039e0f5c1f69224832b005c1c88301213e03e41e481cf030a16720b3c9cf15b249945d2401d803a) (ReplayFast.packedGroup 6 0x865f3803d178100462e4809c8017008423784928007000c0058c1080071cc40058003005a1c6438b80110d42076c2f0803701d900460058cbd0022018c007800b249621047998e67108e1d2c00187310e321a843468717005a01240ed83690da21b3432086a91982349435580dd01be03b47978d010dfa3ccc916815f1a4a036c240855302de0dcc37f8c6d127a31140378f650036431477c4063801e002c5c040119422002e00780030022030c03c808f16ce11cc01687310e32002c054812101d21fdc7998f2f00c603940808c2a81870044047800f00f22d9c001802d0242076c39880ef0e321c5c3fb86a1018504862308bfa81df11cc07440c3805a3ccc79780c301db01b405440e9892e0dc461540c3859a30640748c1c811f01e4008800f108221343fe8b671e663cbc008800303b600b40a280a917f608ec2308473092e0d3c1b5837100ee2eac616808f180501e64f2801180f2000c0ed8011018644ec00180790022030c2e5860f0fee1fec3fa80ed0bc2161407782a881db0c1c0808d1119b9030e30787f71e661fec3fa8f2f015204ac031c5e10b16333a008c00303b603b489d807908e6172c23180a9018604cc3fb8daf092e28bc2068011069e0d7c2ee87c70242464423985cb0bc607f40af80db14122efc031413380f202a40618f331e5e28bc095c0e50bc1030e2318841109a1ff406580c282431e6c4468375011e018a076c0790006076c016814501d903be2e981aa81db118c054910701da28842df82cd203221341a887fd018503b642082cd1441030e79784731b5e125c206834f145e0dd406189f281d3039408040798006003c4e280790e621c645c5814309f207ca058d13b0151027623a85c480f316fc1158b9c8017050c6a584fb03e5000e0058cbd00f21704005800301b6003c04e8b5f05161204609409d80f2000c06d82990016284203ccb21001701e4074800b01fa279203cc00b01d217042e5800301b611cc0fe8f330fee39ac20687950ee23c7c08d807908ca125c07e88cf005a0e9c5bf89fd013a0b3c112805d143e02c4503400b8306003c074800b138902c60bb8138811f48a435480ec8007000c60880b1000603bc2e5808e81df000c0b340b180062c8202fcb1f15ce2c1c1c38ad7243a0d12001c0e90006003c00580fd16cd002e07e85c1018a49341b28e371b861e343b8846f081a1dbc4218b9b24c604042e3810b0b0a02a404081d3030a2dea001c13301d2172c232802d0006279c4ec89e3038a02c44eb89db00be0d3c1b6800b1391017e2e58465038a11cc2e08e55092e04a408f87f70ff2025c5ad4003833a00b402f812101de000c1a783a706be0d9c4e88a07001710cc09540038e2211cc2e584650b82075c80c8e55092e002c094811f0fee1fe479982130ee2178c0fe80031be5048679a8a2c80bf172c2328a0113fa0714063805f0b220482099c00f138903a601689b102ba172c239813315de2b8c1b88461092e1fec3fa80e88267183c3fd87f50bc204cc05480430591031e2e585c10bba109c063410d8bbe031e4208f33245a210c3b885c108d607a475780c7021a025e79981d90e22120410980968307003c5b3416d8b822b420b3c00f170103ae7998f2f01cb065c91640bf805a2fea005c0ef0e2211942e084730b960764065835101d61fdc72a81eb1e663cbc1098129023e02fc2f181fd0e461564072800b213903be0ec80ef0163119411280b10fed04ae5ee845911d9048623285c108e6172c46783670fee1fe472a8f330ee2048409585e303fa07ac490800282bb003c56840fb958e0b3c5be405380a6473c156400f801e03ec0ee913b015202640d941518aa602b608a818c80a3053c58b400f80a2003a01fc5c108ca0b2a007c00f0b8e154c01f85c10412398c05681c300c32534652403f801e171c01f800f0b8e175c1048f4b00562c645728ca5161e2bd423381c4807f121c2eb82091cc63cec4d38b1915ca329457a80db005f0da4017400f801e075c2eb8209005611a410a84871e76036c01f815b19de0a64617403f8716171c51789f314561fcc4f240118b16286a007c3d901f6077401685d7041248cc10a848700c23cec0078011098a0e7422f82e30c061a1c38d84fd0a0645ac29b803f053e2ca20a3c02d1619041e2548253095503ee02880fa80c7018c4f940fb81f6041c2e081471a1608240a8815d0b92059c9318c0882cf172423a83fd038105760ae8cb0828f041c07d814702ce17240b69263182d05b6731816d02b630020b6d26b0f0e3cbc67d8c9482cf334c60e85c71b5649920a3c2090056041c0eb80fb13de289c0a389e082bb30747928c5282a303ec5104107966603ee2df80fb02a2041c2e480f9026349841674107805a04c43c687710ede210c166820902ba059c6858b9f188e284c60980db06a603140834167815202648e6415d805a04c43b88843059a05742df81671a1633020b3c4691846316404c8a27193a0b4c6c8838b08ee0c420aecc6f1a1632020a8c0fb0b7e082401582cf0ee2210c701802b059e1dc43fc812d08ca05441618c6482a3123c1408dd31ca904c61678a0119e62ff207dce6302a203ec6858b2081f7082401585bf1692172407d85dd1082210c797813102ba026457e8b131b1a0c3a0aeccfb162d05462eb8f4b041200ac0a885b10b66)))) (q (q (q (ReplayFast.packedGroup 6 0x27fc51780cb00aa03040018a27028e278c23382d3009a16fc7bf86e1143d013602a8997009a1b8450c89af0b2e048c031404d80aa265c388847d0b96076450f8593043601fc3768e8b11f6014c42089af194a1aa406d8321141e0bac0ed84bb090628640278569009a09b41f78137085e05fa0a3c055144e172c68d888d0fea25347bf81db227601540608003142a1782065ca2f145601548c885530e2211f42e581d91a361ac4443888b111e41543e587fd02be05a44a68f7f02722644793898b06aa0b4c1f480cb064a0e244c982470906102c200865b085e0e04758400788c2001a099c41d00aa181c2c6813280f7015403d8002827301540834133933a009456741079e4e000a082c0550006292a070c055000629b49328a3c817f01542ef40b3a4c629d2057c0c10005020e02a808301c209d204ac58d00e901be04f805580aa0bba010c0210129015603780550e4e077c469801680df02bc0bc872700aa005c7a6832f0b963eb40f883070e52062202ac0550529016e00b898e80ab02fc393805b00aa1c9c08387170dca08c40bc8f3102ba1e2c32187db06f20b6c1f0813280ab1c9c43d81790632041419780550166077a02ac179020e041419781db0e4e21ec157835305a6119c38b87190d421a34118839f03ea076474f80e308fa04e43ca87990f7e1dbc3e582f305ee0b54191820d043e02e4326864303e6051c1878ceb0d6604cc1c6838f090610bc225806f00da0154803414782f21c9c43d82af06a604246674107828e3dd405c81790e4e041c15791f5076a058418c8643063e077a083c727028e47340998f750172126c08d87190d1a041c2428963095607fc321410788ce0b940a38f7501721c9c38c868d02f2041c18c848705a60d4c0ef82f717123a7a0a3c32f028e1c9c4b181790c860576393871910f61a3415780c505ea49aa0a3c32f02f20c64082c7270e3221ec3468105055d050e10f85a882733a7c071847d079d04de7818f0109da386a099cca70e523292098c5c10b8e161c7e3412f8b0e1e42063c0c7198104ae0918127163504a662882ed0a26170a090cb0511b62bd2086ca45038a28da085cb211692040620e801081df005c54540ed88c20712074ca85038a2aea014c3a30051039612480e4805311fc388802881cb0e2c20880e4816f10b405b40e588f20f9a06cc5bf038d031e2a98372801b175c00640c3912e088a05fc2ef10fd009e2a980268177067400b40a1873e061a046c39f014101c6244821880a711c43c140058dea001201ec5bf0541008622c8270801b077409740078e5e16e2001c003000e3052001c0030042001c0218c208007001c615800d12f6210c3b888410b16003c0038b671e6608ec00685c103ae000c003802d13ca2fec4838c2f180a36c42348f4f04ca047c3888481096e34942188483025202ec1f786ab00e10036003802103de2bc2003c08d000e172c93185c1145628bc4a685cb24c617040868a2e800f000c003808d004207bc5a28b4903de26c48c38b0312c62f0c58b919100860262003c02103de2ca401081ef005a001c006867f168a00f456f400d804207bc0a34007a036475c689823d047e44740038053001a17ec67b409d9372498c562408d804207bc0078081973a172403cc9c524c62b42010c02118360084615802101b2000c0408f75017201e42df802113ca027c5f98f6d175a0dbc116808d182902060108079017e020423480d9013902060108af080ff11a404e4079801e2d9c010c0c300f2020403f80031eea126c09a927b005a012401080b90c12336c6288f6d17a2087c1a28e9909463a3c2088c95040219fc13940c3804200b463c40818042003c5c5407f801e00845c580790b96498c59940798042288202ecee51d5a128c704404587560ea404d4021801e008402e8003008a00b40248f75017216fc5c28c751996172c04f83691896177c7b688470cfe2f2c3b7821f068a042c74a8e990946407a01ec21f0cd23a52010c05d0006011401e849b1eea04d405c85bf0b22172c2ec88470ede496c4208f2f1e660c6c03c8d25245a48a406d815f0d520084069834b0b3a47e2010c5bf0b22172c2ec88411e5e0c6c05c88470ede496c03c92290d523ccc916815f1a4a036c5f1836901a608b41a58081010a1674010843103a501e66328f6d17cd00f6022849b005a012402e85910b7e003c5bb8003001e00f47b6867f0aae2d6419f808d1dfa072470c405d9436000c022800f005a01244e289ff24fa172c24d8f75026a49ec2df85d910823cbc5158a2f01a6109c91489f30d523db402e89d30cfe0d2c10f86690b3a3bf2022c00f005a01142c88b8500f231d2022c045005a003c03f85bf061a2ca203fc5bf135626fc4fc846b00fd02762df807f825a018a022c0c30b7e0c34001800f005a031c072807f01d22d142df85cb0bb221042338843108e205c3b8831b061a000c17e848505d6132c04e801d17860de4022407f8b7e172c2ec8847102e210c3b888411e5e3ccc18d830d01d248b459d8d01090201fc2ae8b4505fa2f0c04e8ade81d316fc1868b4881cb0c3458640c78b7e04da061c00f005a16fc75489c50bba210c3b882b7140227f406389a4813b023433484f0811f19640ba40798b7e172c0988b2880c7172c0fb85dc807b2e745cd842716e500de5ce81b71721) (ReplayFast.packedGroup 6 0x2a140138061002600642e480290062003c00f8282801f01540078a6924c628da018c027090e175c009802b00aa2634018800304ba398c4e58e5913d2104418e4061803200a401d80270026445402a800f14d228dc2078a78809f172423a80068077004c4f9403180260154057898c80530064009802700f62a0c7088013004e01ec015805514f209ec23a84610062125c2df87fb14fa1fd40658f7114f500666328013802600a40ce8019004e077401d913b009e163404c8719048a43e2027c055009e178201dc0270076384400c804f08560154701404f804e00a401d8e11003200ac42088431e5e1dc446b8f31168900ee013802903ba015401d804f22762834054404f8052067400c80270056013c2e48b9501da0bea027c05500761782022c383013900ee0148027003200ac420884d1e5e1ff413b88d71979004e0148019004e00ac0098f310f0e3cbc46b8a2a8027009c0098e111361004e01d89b10052009c0ee805522760064015808511b6009c0098a08807700a400c847f0b92009c0158a210b7e013c50840298052006401d8045148e00a601480550006009c68580450032398c060815b0e16000408a85c100c1014e0ad870b000204540988c94805300a403f805300aa009c015835900321724230804508fe10940864053808a01fc00c8a3d0b82020a014c04500aa0064013802b1efe28442e489b10bbe075c230847f1082210c42687710ffa3d3c24b8029092901160138e11004e01ec02280190b9200ac0ee805500a6021489d808d08c2071416187fb0fea2aa406c8aa2811b01ec54b85bf0107253454d4053804e01ec00c85c90056014c23080e880a701ec02a8a9b11ae2a54029888c808b009c03d89988033009c04680450032384401581dd2276339c02a891f169100660468045004e00ac1cf819d0032020c045c84300aa085c2f04083873e0c4a00cc4871eea126c93d8018808b0114517808d004e00ac0ee808b010602c2045c045004e07740588045145e02342c6808d004e00ac1cf81dd00aa175c793804901220e0c2f08847108a21343b780870ffa0e14655808b048202e40f9811b049a14e40dc8f0507563bda022ca2f011a0674013802b073e01140ab809b011a009c01580830182024404fc3831cd9026e09381231669020e02a891f0b1a2c8c1cd8b46808b28bc0468027005607742eb8f270b7a02442888045015202340c08027005601542f08847108a21343b780870ffa0e146588cab024e1654084841301b62e7c64840458b1a01142df8cb107363372022c58d012201541d78843108e211442687bf10461d2c04387fd070a32c465f8c13024e026c29682d308ce1b9437380830e361a3416a82f30d9a011435686af036a058c128409d833a015439887170e320504147408d957e01fc01380550006007c0ee828480ff015488a800280df4984798404f88c2013a029c7f51ee1013e02a8118809b17042df8b34804f009c5cd804d0b92014c060802700aa013c037809d16b901be02a894d0b82018e0408ac2809f014c065804e809b015402980c10006013c026802717262da4370805515a61704181830c80a7009c031805316e6154c02a88d7111a1fd42f0858d014d014e031804f004e014c5b9816d1299013e013804f0182018c5b980550006235c44687f518761782031c0271739013e0138b9d00aa013c0018b7300aa253446b85bf111a0dec527404f9eba1b9402782ed16d604bc04d83f71589013e4a68f27023901364e2802780aa0134016808d0142009c0278be900aa3a7c7998841059a336a027ca2b004f0134046847d0142172c02a80271d3e038c8c3809f06ba3ccc8e585c10b7e210405c8062804f009c02a8be90059009e02a839f004e028404685cb00de464468d86b1111a41543fa815f059a013c502406f811a11f41cf80270142015451185bf0b0e0be40af81711416013e02a802d1eba44543798ee10cc221b2026c06f18c2015403f80c10006013403780d30b82013c51b8af9060a0fc2069c05500fe0304026806f0b96177c421877105fa013e027807f0195013e02a807f0182000c026806f009e16fc14380dd1899013e02a80c100060bb42e585df10861dc4027815701a63cc49318a6881a70bb457d8a370b26049c2d38e70809f0154060800301ba0212025c1db0ba612ec1a582a7009e012c069814109f903761ef8c2880ff041c03f804d026e01bc542805509021c4417685cb03b2014c58185c11896177c478828b0e7e162c420884301be037435582f90252156c279881a820f01fc037810682531dc42348f4f21ca093a083c137020e04a42df8a7c826f01547c44129890201547a88a84820f015400181071e4e0a1a083c05500063c9c02a85cb0bbe210c411884101d63d743728129160501fe632806f809a3a7c3cd888d00fe01548c3806f0b82038c08381371e6621040a3858521f2145402a913b02e6140c699414780aa178209bc05303cd041e2df8cda80df01bc026407f809a3a7c799884100aa01fc03785c10b7e2d1c66e8053157a0fc4666407f809a3a7c799884100aa027c1ae85c10b7e230c2f080b900c60304001821700fe032e0ed807480ff015452483f11655018e02a85e10b1a018c03f8f75149101fe0298b4880c7015455681071669013602689f280a701543098002809b)) (q (ReplayFast.packedGroup 6 0xec0078157009a03040068057002a2bc45a285c900aa17744228087024e043c00a800d06d239d4736837909462b540888e6e80af269c89782970fbe01aa029c055002a2b9c233810a8077154c00a8052807300f42e480150072003c060804d007600442df8f7f1482107401281c0809b0304007801500aa17042ee88430ee23cc47a782cf051a4994537403b8072003c01e801500aa00ec2df82c11efe29042f08841108a3cbc0438058807700e401e85c900aa177442088451e5e021c01d804d00ae016600a800f02ae2ccc060800f0b9200540068055024e043c02c8af115be2f0c05a818f00f1016602a809904d1015e007804a809b172402a85dd108a021c4218771001e005400680a9147a49bc09580fb021e1204055825515ad00ee00a88430ee20aea01cc03d0b92015401d846108ea01340018039123e04c41e183f48073005402a8003001a00442df8a410c0e082408e401188ea11842e48015001a01546f380111c8e3a4437e840d083a0ef4354834f0071013600a842b001a0b6423a85c900aa391c74886a9069e1f24193403b807a172402a803b009a247c0988995152e49940228a6e809b00ec00a81570aa600542d08b330096049c738404b802a291a022c00d00830b641bb8a53064d00ee0068553007601fa01ec041001e00f43b8808a8083005402680550b8e17744218771007b005415a403b80aa000c16c8f5d0d4e0ddc936813b0012424411086fa8033015400688e900050056030803d0076076c03a8015003100f600c803b0176067406e8019010a00562c68147003202ec00a88411e663dcc5bb403b802a006405d8c8a804f015483780bb00aa096c50540158032076c0138095004e00f400c81db00aa00540258ca502d601d200ac04b002a009c0ed913b007a015400c8045010a236c2f08845010e0674006803b0936046c0878c0517820da41bc80408097009c0ed913b004e005402a800d003200f402285e110823cbc1138085033a02ec793813716ce01240a6807b16b201542f08845010e006407f8f45021d009e0138c6b0031009e00682090096009c5cd80271e4e2d9c00a8369008a006405d8049033a1684006808d00ee2d62013c03d003204dc042805512f2174c02a82eb09b20a9c0d64015803200542c6808503b644ec00c8015033a285200ac027008a00f400c800d00aa015c00a8227010a236c5044057804e076c89d8085138a00f409b8018804f0034104803d003202ec02a8a2b144227142df8481069a12dc14580270109012e00c80bb033a0372022c1db008a01d402280190b1a01543988308808b00640228085003202ec0ed8144808b06742a98055029500f6517829b007a01140428015173a006402a804b07e2333a025c01910823ccc4508ca6808b33bc0068019007630bc02a858d0bc221140438369008a0de4653808917cd011600c858d0aa60674020c49b1d5a37343bd871a807b01040428015173a076c89d85cb003202ec006803b0092067402a82170bc22104799804b19be00f45f3404199de00340208045044e2e72022ccdf0aa600640ce85a10b1a02ec006803b009201541be8c2f0dca0da402e404180aa00642c685e1108a021c2a980bb001a00ec0248169052601041b4804517cd0106006803b185d00ae23a854f14e9006600c848f0535006600c813915750066015801902722a7400a80568057006409c80171516076c015913b00cd00ae09c8017001a0a6c0158379087e121401d804914ea016424d8c290082295419880930656082a02cc139011a299a015c29b0272076c14e8085227604e452a81390056003401d8a7508ce12142e4805515562a442df818b1f0d006600c813901dd00660068489003204e402a829b00e2126c00a8f7524f602e4067807d00b2080c09e83970662036c19d833d18f61684196840b24ba13e452981b1032501c609c800d003200ec0158071001a0dbc1b4810517862962038c083010a04e4006803b03b6024453a8a55227604e419c82d11eea02e402a923908ce005c006803b009200ac049821f068a0bc425180710f79024e00c802b00aa120409c801709720a2c013873e81232bb40064083803204e400b800d007601242a98a7506d2020c533821f011a053491c8ffb1d1a128c10082731172082a046c21f18f616847494083805604e40068bc314a901ee2e4800d00aa0de405a842f04aa3efc162407786f23ab2033c13900ad0186104800c809712141bc842f04aa0b1c0fc81a30d490116423874b10823ccc00684850b9601541bc842f04aa0b1c0fc86652152024a01dc0d7037600c6353913c805704e455f402980aa1fdc3fd80eb1269009e35480db0095006609c899880271184080400f80aa02ba006c0270026077402a80190b92003c006803b005244ec01580c115fa498c5f6402b80aa003c2c6803b00260034013802b123e17844218771024200642e4802900ce0bf2014c013004e00ac14380bf10861dc479880131605003600780271c220774018913b0152163400c802b00aa236c014819d00263c9c0a68077070600342f08847109a1dbc3fe8277187e30e4120848b0172080c0f985a5047100c601381dd00560e7c0078e1100523c9c03b80448053009c0078e1100321724009802b03ba01544f582770ff61fd410d89ef22762834513400f8026) (ReplayFast.packedGroup 6 0x21c1bb802300e600b4014801d018a107c0a140738102005c0ce8087010600b401b80730416023c80e4073893601cc2f682730362101a045ce11006d022605b9100810f128c006408386ee007c90e408186f2005a039c07322a101fe8c380168003000407b407d80020f6a03dc001014901e600090d080ef000421040238002008a03ac0010e6501c60008b1480df0004651406b80022a9a033c00119c1018e0008b7880c300045ba405f80022a2202ec00118ed016e0008c8680b30004521405780022ada02ac0011765014e0008ba880a300045aa404f80022c72026c0011615012e0008be0808b0004674403f80022e6201ec46b062d00ee00083b50e4e3db412e8ce90002317401cc00102ca001a01bc001168100ce0008cc8806300047c2402f800202f200ac0150aa600860008328802b009c24d8135086200542a981db035a0c043dc8399219a03d4010402d80022f7a015c001194100a60008c26804f00048b48a28804b00045cb401f8002008c514401d8002321200dc00122d10056000800f002a02f49248ada8033000460640178002317200ac0070002003462e80011e4e1c9c5cb80010b9a003c0718ce9005e309a008c00119ad003e0008a28801b00043ee4007800233b2001ccb900030154000802d002e003410291148003001c2e48011000201540078207002a001c2e4800300221704000800d00aa03041bb80410d4e006c1528f5f0bba245405c8348801f00044ff40038002005400780550006007c0068377000e441416e40158022000403f8c8b002a00642e4805524c5006688a8bf5007e2fe200ac00100aa016c4fb81a101f226ea008c01500022c32003cc8b000300040088007003217046fe801b02f6172406080251ed2161417f85c90b8201540ac401b80aa16341178fc91521006600a801a800f00040088019000e030400e85c10b9201540378d6f0b920154059402580aa289c9318ec0803b005400880010037009c02540078032172400080070022005400680550aa6163466c8a4724c6010453a4019800237f400840018032004400785c7000e003402a800306ee0b6400f870b003600042e086a7064e44f412e80b904ca1e1c79780eb006d000600780150292000200cc019000d006e00a800d00aa2d242e085df10861dc40aa8264800f001c00d801d004a003c02a814f002a014450485c1009e329200ec01b003a00960648024803b0154001800f003e031c0c6401b80fe006c0038011005200ac018801d015100c62a98cd9081e4454760402b80aa285463d80fd24de30ea014c11701522e5400ec0550565006e003801b001e0304054926f0022005402a8053019a0074013c597165100762c289871462067c015401b802200542c6807f148d001e0068055003a00ec2348007123e3cc4060877100361fe401382091705001e00e803b0b820154003800f01822a7c4cd82671b8629da003c5c7003a00ec2e08ca7198228bc237800719dd007602a803b003a247c054926f00362e7200ec01d001a2e747ca8abe803b00ec00dc055198203f451740138b4239c2008c03900aa01342e480110026006c00e85c10bba210c3b88f3104ca02e44cc926514ea00c4006401d8036005402a801d0052012c019897900aa3ccc4508af116763da40404033802a2c5a014c01502a1007600a80c1003e02b200dc00d00aa000c007801b0b822ed4421877104ca02e4018401b80aa000c00f870b001e005408a80008027004402685c9002a015403f80130b821774421884d0ee21ff4798801b24ca4454070822514d5006e4c982251321004e026801100fe004c88a85c9003611ec00e8413004b015421e9124803b005402c80e080370054587805701cd004e00a80551efe261c00989a8802301342e48055007a004400d85c108d2177442187711e6209947a78033023e00742e4805524ca011453a401d8b9201542ee8841001a0c5404b80611311006e01c804d0022011400d8025002a0034576921d003a2bbc59c8add0a2a087c6b4870e803b005402a85e110861dc4578801d083e087c10e8344804b018400a8055026e018a00dc03d0095004601e804d0b92005402a9115002217042ee8843109a1dc43fe8f31003600ac070401b8b82172402a85dd10861dc47a782651e6221343fe87f508d2075c388898b132611d415c91af07460b9c2284011809a00f40089115002a00e402a80290152145400d847500b210743f280250ff61fd41f88b2680b3005402a8a351226291200dd26f001a122400a8055158e12042f088410e1e0bac00d845d00be140c28092348053003402c820908ea005402a8133146a28c4014854e80b3172400a800d01c204dc1048ac6802300547bf80111351014e00a8b20809b015401d8053009a0154060891f157d014e2e0800d00aa000c0078bb510861dc413280b900624452026c8dd0b8201544cd830d14ed00f60068055000623a403f403b802a2d2201cc01500aa00f42e480390076003c026805308c2015c7b581a680af10741dd4053807a172401c803b009a03040078711002a003402a80530b5e16fc1608a41165a2c44574848508f60e2c23385e110823ccc3f5912f05a204741a081dd0e1d014e00a803d007200ec00785c9009a03040258053166600f42e480550bba211404388430ee2210479980150072))) (q (q (ReplayFast.packedGroup 5 0xe00186a70051000e013842f0d1a384401b800f091611ac062801300ae05f4001820301b600543e2824300e6441200acf230e9a079407981028027009c708803708d61a3400780c500261e343e182430066009a009c03700120c5a000c0271cc6007c7088157000249bc00980c300ad002601b81230099001600b800900e600140128007001e00a400f8049008a0da47468bc30059001638d8015090a007c00c8f750936129421f80cf0009006638d8015003e1c6c1d0804503b6003c24d8c2906c6044c01483690e1e006403b8e88802b121400f81ef220a0054252849b0742072c0de8135027e06b2004c985002e1c6438d81db1bee0b6400f8073090a016c02f86dd001201946828034807b012c091802b071600f4003805911b60184033403d88d21e1c3eb803d076e054c01440619e6644bc005403fa1ea01ca001c003008a0da401f4015802a021202fc7130275000e001837100890176253901680b70b64242845e80b31c9c006405186d20dbc029404d80460072025c02b00ae104c00e402d80ea00b2000c00100b2017c096806a8003000402e804c807f00a401dc00d0e4e003c00f803b00960144034807309460ddc022803f00c6461c037403f84de016c030803f082203c435891d280b7092413780e3230e016c8014069807609bc00f804700a2012c01d801f00d2003a02dc41100b501a613780250056005c071824906ae20340364051801e44140228073001a1c9c0289187000d0146012804b9cc601a201dc0710076012c00f800f001a1c9c0288079230e011203cc073008e015201dc03b001d01c612e802c80db00ac00b8025003a039403340699a160082005c00b0049013e0ce81e3024609aa023c2d9064d00ce0398a528063007402b841f0059002e0058e11004d002e007801f01060774019804d00b244ec017815700021c9c023820924de013c03884610062002c0a98088808f022c019c033003e01b404181dd01aa034489d80a3008e055c034406d8066007c0ee913b1eba1a9c27e8079098e01b2019c00f006602360628028806700cc014407b9c7a128c71f4033808a00cc046405d824a0172019c1dd001e44ec1b4801f00660174679878d0ede090403d4033801e0da4235812303ca1e343b782410065023604180568113082404f40839a16009a040c46903ae0b4c06287eb0f0e07b203cd2051e8e1c6a039c017001e0204039802d011a015c1bb8083010e19fc044807500f23a52046c08306ee021c011808d0056104400e408d9d1e01d6046802880e7005c0078081010e020c1bb807300520674016807500463a3c046c21f003901ce00b800f0102) (ReplayFast.packedGroup 3 0x7c005402780e6294c011804506de010402a401f8046067400e801f001207d40228059001a1cc4009800d0e62007c0228023004e0d3c1b7836906ba294c02a804700a5009e01381571cde021c7364027a2760ec40438d70803f003400a8730803b008c0ce800d0e620074002803d006d00660ce8037007a013200ac02f000b011470886ef0e2600143938038802700c40258007004a2f0c03f4003801e02e40628f75006d00060138e11001e398c02b80090002000c38d81dd24de175c126853700fa39c2001c6a70006009c009803f2209004e001800f0d4e009c7088037011a007c018800f001a011402884f900f5)) (q (ReplayFast.packedGroup 2 0x60048001003601640228025220a001c8c380728017002402180208013015c00d800d0012002a006c01500460062005c0010049002600e819d002a07d4006800b013205a4011804d0012011402c8013003e0d3c1b7836906ba009c5298052803f067401b801f0546021c253804e803f39ec02e8e6c8017) (q (ReplayFast.packedGroup 1 0x14005804d006e11a40eb801b001200ec02c802900020044003800300561c440f6838b08f61e1c04087eb00e6005c16884850412098c012400b8016) (ReplayFast.packedGroup 0 0x7801b005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29088 : (runProg 6 (evenMask 217) (s29088,get4 s29088 0) p29088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h16 h60 h80 h94 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s29088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,(R (R Z4837 u72 72) u127 127),Z768,Z768⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨(R u113 Z2510 113),Z6768,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z998,(R Z4974 u112 112),Z998,Z998⟩,⟨(R u29 Z1569 29),(R Z5642 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z7300 u16 16) u80 80),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z365,Z4343,Z365,Z365⟩,⟨Z1128,(R Z5111 u120 120),Z1128,Z1128⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5986,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3018,Z7590,Z3018,Z3018⟩⟩,⟨⟨Z546,(R (R (R Z4726 u60 60) u124 124) u127 127),Z546,Z546⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5265 u60 60) u124 124),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2240,(R (R Z6330 u16 16) u80 80),Z2240,Z2240⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z900,(R (R (R Z4886 u60 60) u72 72) u124 124),Z900,Z900⟩,⟨Z1430,(R (R Z5496 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u49 Z2528 49),Z6832,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4034 u72 72) u120 120),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1018,(R Z5014 u100 100),Z1018,Z1018⟩,⟨Z1641,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1641,Z1641⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7414 u16 16) u80 80),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z466,(R Z4429 u100 100),Z466,Z466⟩,⟨Z1167,(R (R Z5145 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,Z3233⟩,⟨⟨Z568,(R Z4753 u72 72),Z568,Z568⟩,⟨Z1309,Z5315,Z1309,Z1309⟩,⟨(R (R Z2291 u112 112) u124 124),Z6382,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z4914,Z932,Z932⟩,⟨(R Z1464 u124 124),(R Z5537 u112 112),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2576 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z258,(R Z4171 u112 112),Z258,Z258⟩,⟨Z1034,Z5057,Z1034,Z1034⟩,⟨Z1736,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1736,Z1736⟩,⟨Z2841,(R (R Z7439 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z497,(R (R Z4543 u60 60) u124 124),Z497,Z497⟩,⟨Z1194,(R (R (R Z5184 u60 60) u112 112) u124 124),Z1194,Z1194⟩,⟨Z2176,Z6146,Z2176,Z2176⟩,Z3325⟩,⟨⟨Z599,(R Z4777 u72 72),Z599,Z599⟩,⟨Z1341,(R (R Z5360 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u45 Z2333 45),Z6478,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z4946,Z980,Z980⟩,⟨(R u29 Z1501 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2616 113),(R (R Z7081 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z306,(R (R Z4243 u60 60) u124 124),Z306,Z306⟩,⟨(R u93 Z1083 93),Z5088,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R (R (R Z5854 u60 60) u112 112) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2939 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z513,(R (R Z4684 u60 60) u124 124),Z513,Z513⟩,⟨Z1213,Z5215,Z1213,Z1213⟩,⟨Z2211,Z6258,Z2211,Z2211⟩,Z3378⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4806 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1375,(R (R Z5411 u112 112) u127 127),Z1375,Z1375⟩,⟨(R (R Z2460 u16 16) u40 40),Z6630,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3639,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z774 u80 80),(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1411,Z5457,Z1411,Z1411⟩,⟨(R u113 Z2514 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z158,Z3883,Z158,Z158⟩,⟨Z1002,(R Z4986 u112 112),Z1002,Z1002⟩,⟨(R u93 Z1590 93),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2720 113),Z7341,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4360 u60 60) u124 124),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1140,(R Z5117 u100 100),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6010,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7734,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R Z4734 u72 72),Z551,Z551⟩,⟨Z1254,(R Z5293 u112 112),Z1254,Z1254⟩,⟨Z2246,(R (R Z6342 u16 16) u80 80),Z2246,Z2246⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z906,(R (R (R (R Z4895 u60 60) u72 72) u112 112) u124 124),Z906,Z906⟩,⟨Z1440,(R (R Z5502 u112 112) u127 127),Z1440,Z1440⟩,⟨(R u49 Z2532 49),Z6849,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4048 u72 72) u127 127),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1022,(R Z5038 u120 120),Z1022,Z1022⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5714 u60 60) u100 100) u124 124),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2787,(R (R Z7423 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z476,(R Z4495 u112 112),Z476,Z476⟩,⟨Z1173,(R (R (R Z5154 u60 60) u100 100) u124 124),Z1173,Z1173⟩,⟨Z2156,Z6082,Z2156,Z2156⟩,Z3272⟩,⟨⟨Z575,(R Z4757 u72 72),Z575,Z575⟩,⟨Z1321,(R Z5322 u112 112),Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z6410,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z4920 u127 127),Z941,Z941⟩,⟨(R u29 Z1472 29),(R (R Z5547 u100 100) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2586 49),Z6975,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z268,(R (R Z4180 u60 60) u124 124),Z268,Z268⟩,⟨Z1038,Z5066,Z1038,Z1038⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5780 u60 60) u100 100) u112 112) u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2853,(R (R Z7444 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z501,(R Z4552 u127 127),Z501,Z501⟩,⟨Z1198,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1198,Z1198⟩,⟨(R Z2183 u110 110),(R (R Z6174 u16 16) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3333⟩,⟨⟨Z606,(R Z4784 u72 72),Z606,Z606⟩,⟨Z1348,(R (R Z5378 u100 100) u120 120),Z1348,Z1348⟩,⟨(R u45 Z2385 45),Z6534,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z4952,Z985,Z985⟩,⟨(R u29 Z1506 29),(R Z5597 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2647,Z7114,Z2647,Z2647⟩⟩,⟨⟨(R Z323 u39 39),(R Z4252 u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1107,Z5095,Z1107,Z1107⟩,⟨Z1832,(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),Z1832,Z1832⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7477 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z519,(R (R (R Z4697 u60 60) u112 112) u124 124),Z519,Z519⟩,⟨Z1217,(R Z5221 u127 127),Z1217,Z1217⟩,⟨Z2220,(R (R Z6294 u16 16) u80 80),Z2220,Z2220⟩,Z3392⟩,⟨⟨(R Z694 u16 16),(R Z4814 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1383,Z5418,Z1383,Z1383⟩,⟨(R u49 Z2492 49),Z6662,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1415,(R (R Z5461 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u113 Z2518 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z163,(R Z3984 u72 72),Z163,Z163⟩,⟨Z1006,(R (R Z4999 u60 60) u124 124),Z1006,Z1006⟩,⟨(R Z1627 u16 16),(R Z5662 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2756 u62 62),(R (R Z7402 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4397,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1146 u94 94),Z5131,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7776,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z559,(R Z4739 u72 72),Z559,Z559⟩,⟨(R u93 Z1281 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2253,(R (R Z6347 u16 16) u80 80),Z2253,Z2253⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z4904,Z921,Z921⟩,⟨Z1445,Z5515,Z1445,Z1445⟩,⟨(R u113 Z2552 113),Z6865,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4112 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1026,(R Z5043 u120 120),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5737 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2796,(R (R Z7430 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z483,(R Z4516 u100 100),Z483,Z483⟩,⟨Z1179,(R Z5174 u120 120),Z1179,Z1179⟩,⟨Z2160,Z6106,Z2160,Z2160⟩,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩,⟨⟨Z585,(R (R (R Z4765 u60 60) u72 72) u124 124),Z585,Z585⟩,⟨Z1327,Z5334,Z1327,Z1327⟩,⟨(R u45 Z2304 45),Z6434,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,Z4931,Z960,Z960⟩,⟨(R u29 Z1483 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2591 49),Z7062,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4194,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1042,(R (R Z5070 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1788 u39 39),(R (R Z5840 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2866 u40 40),(R (R Z7454 u16 16) u80 80),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z505,(R (R (R Z4579 u60 60) u100 100) u124 124),Z505,Z505⟩,⟨Z1203,(R Z5198 u100 100),Z1203,Z1203⟩,⟨(R Z2188 u110 110),Z6194,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3351⟩,⟨⟨(R Z613 u80 80),(R (R Z4795 u72 72) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1355 u94 94),(R (R Z5400 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2398 45),Z6554,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R Z4961 u112 112),Z990,Z990⟩,⟨(R u29 Z1555 29),(R Z5610 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2652 u60 60),(R (R Z7195 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z343,(R Z4276 u100 100),Z343,Z343⟩,⟨Z1116,(R (R Z5099 u60 60) u124 124),Z1116,Z1116⟩,⟨(R Z1843 u40 40),Z5954,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u126 Z2978 126),(R (R Z7486 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z531,(R (R Z4706 u112 112) u127 127),Z531,Z531⟩,⟨Z1221,(R Z5231 u120 120),Z1221,Z1221⟩,⟨Z2225,(R (R Z6306 u16 16) u80 80),Z2225,Z2225⟩,Z3397⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R (R Z4822 u72 72) u120 120),(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨Z1394,(R Z5427 u120 120),Z1394,Z1394⟩,⟨(R u49 Z2496 49),Z6710,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4864 u72 72) u100 100) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1421,(R Z5490 u120 120),Z1421,Z1421⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z167,(R (R Z4012 u72 72) u100 100),Z167,Z167⟩,⟨Z1010,(R Z5007 u112 112),Z1010,Z1010⟩,⟨(R Z1631 u16 16),(R Z5694 u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2760 u38 38) u62 62),(R (R Z7410 u16 16) u80 80),(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z455,(R Z4407 u120 120),Z455,Z455⟩,⟨Z1154,(R Z5137 u127 127),Z1154,Z1154⟩,⟨(R u109 Z2116 109),Z6046,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7823,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z563,(R (R (R Z4748 u60 60) u72 72) u124 124),Z563,Z563⟩,⟨(R u93 Z1293 93),(R (R Z5306 u112 112) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2266 u60 60),Z6362,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,Z4908,Z926,Z926⟩,⟨Z1453,Z5521,Z1453,Z1453⟩,⟨(R u113 Z2556 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4134,Z247,Z247⟩,⟨Z1030,(R (R Z5050 u112 112) u127 127),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2813 u39 39),(R (R Z7434 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z489,(R Z4538 u120 120),Z489,Z489⟩,⟨Z1183,(R Z5179 u120 120),Z1183,Z1183⟩,⟨Z2166,Z6122,Z2166,Z2166⟩,Z3320⟩,⟨⟨(R Z591 u16 16),(R Z4770 u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1333,(R Z5342 u100 100),Z1333,Z1333⟩,⟨(R u109 Z2321 109),Z6454,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z4937,Z969,Z969⟩,⟨(R u93 Z1493 93),(R Z5576 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2605 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4235 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1070 93),Z5081,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),(R (R Z5846 u112 112) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2921 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z509,(R Z4659 u120 120),Z509,Z509⟩,⟨Z1209,(R (R Z5205 u60 60) u124 124),Z1209,Z1209⟩,⟨Z2199,(R (R Z6234 u16 16) u80 80),Z2199,Z2199⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4800 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1360,(R (R Z5405 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2456 u40 40),Z6586,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z994,Z4968,Z994,Z994⟩,⟨(R u29 Z1565 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7294 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z4316,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1121,(R Z5105 u100 100),Z1121,Z1121⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5970 u16 16) u80 80),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u126 Z2991 126),Z7511,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z542,(R (R (R Z4712 u60 60) u120 120) u124 124),Z542,Z542⟩,⟨Z1232,(R Z5253 u112 112),Z1232,Z1232⟩,⟨Z2236,(R (R Z6314 u16 16) u80 80),Z2236,Z2236⟩,Z3417⟩,⟨⟨(R Z746 u16 16),(R (R Z4828 u72 72) u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1402,(R Z5439 u120 120),Z1402,Z1402⟩,⟨(R u49 Z2505 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),(R Z4838 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1408,(R Z5450 u120 120),Z1408,Z1408⟩,⟨(R u113 Z2511 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z146,Z3880,Z146,Z146⟩,⟨Z999,(R Z4975 u120 120),Z999,Z999⟩,⟨(R u93 Z1580 93),(R (R Z5643 u112 112) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2682 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4353 u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1133,(R (R Z5112 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5990,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3041,Z7612,Z3041,Z3041⟩⟩,⟨⟨Z547,(R (R (R Z4727 u60 60) u124 124) u127 127),Z547,Z547⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5267 u127 127),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2241,(R (R Z6334 u16 16) u80 80),Z2241,Z2241⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,(R (R Z4888 u72 72) u127 127),Z901,Z901⟩,⟨(R Z1435 u60 60),(R Z5498 u127 127),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u49 Z2529 49),Z6839,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z4037 u60 60) u72 72) u124 124),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1019,(R (R Z5017 u100 100) u120 120),Z1019,Z1019⟩,⟨Z1650,(R (R Z5701 u112 112) u127 127),Z1650,Z1650⟩,⟨(R u126 Z2778 126),(R (R Z7416 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z471,(R Z4452 u112 112),Z471,Z471⟩,⟨Z1169,(R Z5147 u127 127),Z1169,Z1169⟩,⟨Z2150,Z6066,Z2150,Z2150⟩,Z3234⟩,⟨⟨Z569,(R Z4754 u72 72),Z569,Z569⟩,⟨Z1310,(R Z5317 u100 100),Z1310,Z1310⟩,⟨(R (R Z2292 u100 100) u124 124),Z6386,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R Z4916 u112 112),Z933,Z933⟩,⟨(R Z1465 u124 124),(R Z5538 u120 120),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2577 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z259,(R Z4174 u120 120),Z259,Z259⟩,⟨Z1035,Z5058,Z1035,Z1035⟩,⟨(R Z1737 u38 38),(R (R Z5770 u100 100) u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2844,(R (R Z7440 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z498,(R (R Z4544 u60 60) u124 124),Z498,Z498⟩,⟨Z1195,(R (R Z5186 u112 112) u127 127),Z1195,Z1195⟩,⟨Z2177,Z6150,Z2177,Z2177⟩,Z3326⟩,⟨⟨Z600,(R (R Z4780 u72 72) u120 120),Z600,Z600⟩,⟨Z1342,(R Z5368 u112 112),Z1342,Z1342⟩,⟨(R u45 Z2336 45),Z6498,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,(R Z4947 u112 112),Z982,Z982⟩,⟨(R u29 Z1502 29),(R (R Z5583 u120 120) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2617 113),Z7107,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,(R (R Z4244 u60 60) u124 124),Z308,Z308⟩,⟨Z1091,Z5089,Z1091,Z1091⟩,⟨Z1826,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1826,Z1826⟩,⟨(R Z2942 u125 125),(R (R Z7472 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z516,(R Z4692 u127 127),Z516,Z516⟩,⟨Z1214,(R Z5217 u112 112),Z1214,Z1214⟩,⟨Z2212,Z6270,Z2212,Z2212⟩,Z3382⟩,⟨⟨Z671,(R (R Z4809 u72 72) u120 120),Z671,Z671⟩,⟨Z1376,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1376,Z1376⟩,⟨(R (R Z2461 u16 16) u40 40),Z6638,(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R (R Z4848 u72 72) u127 127),Z776,Z776⟩,⟨Z1412,Z5458,Z1412,Z1412⟩,⟨(R u113 Z2515 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z159,Z3884,Z159,Z159⟩,⟨Z1003,(R (R Z4988 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u93 Z1591 93),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7398 u16 16) u80 80),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4365 u127 127),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1142 u94 94),(R Z5122 u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u103 Z2021 103),Z6014,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7735,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R Z4736 u72 72),Z555,Z555⟩,⟨(R u29 Z1255 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2247,(R (R Z6343 u16 16) u80 80),Z2247,Z2247⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R (R (R (R Z4898 u60 60) u72 72) u120 120) u124 124),Z907,Z907⟩,⟨Z1441,(R (R (R Z5503 u60 60) u120 120) u124 124),Z1441,Z1441⟩,⟨(R u113 Z2549 113),Z6850,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,(R Z4084 u100 100),Z194,Z194⟩,⟨Z1023,(R (R Z5039 u60 60) u124 124),Z1023,Z1023⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5716 u100 100) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2789,(R (R Z7425 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨Z477,(R (R Z4503 u60 60) u124 124),Z477,Z477⟩,⟨Z1175,(R (R Z5156 u100 100) u127 127),Z1175,Z1175⟩,⟨Z2157,Z6086,Z2157,Z2157⟩,Z3273⟩,⟨⟨Z579,(R (R Z4758 u72 72) u100 100),Z579,Z579⟩,⟨Z1322,(R Z5323 u120 120),Z1322,Z1322⟩,⟨(R u45 Z2298 45),Z6414,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z957,Z4922,Z957,Z957⟩,⟨(R u29 Z1473 29),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2587 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4186 u127 127),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1039,Z5067,Z1039,Z1039⟩,⟨Z1765,(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),Z1765,Z1765⟩,⟨Z2858,(R (R Z7446 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z502,(R Z4564 u100 100),Z502,Z502⟩,⟨Z1199,Z5193,Z1199,Z1199⟩,⟨(R Z2184 u110 110),Z6178,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3335⟩,⟨⟨Z607,(R Z4785 u72 72),Z607,Z607⟩,⟨Z1349,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1349,Z1349⟩,⟨(R u45 Z2386 45),Z6542,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,Z4954,Z986,Z986⟩,⟨(R u29 Z1508 29),(R Z5603 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2649 u60 60),Z7116,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z340,Z4254,Z340,Z340⟩,⟨Z1108,Z5096,Z1108,Z1108⟩,⟨Z1833,(R (R (R Z5865 u112 112) u120 120) u127 127),Z1833,Z1833⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7481 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z522,(R (R (R Z4698 u60 60) u112 112) u124 124),Z522,Z522⟩,⟨Z1218,Z5228,Z1218,Z1218⟩,⟨Z2222,(R (R Z6298 u16 16) u80 80),Z2222,Z2222⟩,Z3393⟩,⟨⟨(R Z695 u16 16),(R Z4815 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1388,Z5420,Z1388,Z1388⟩,⟨(R u49 Z2493 49),Z6666,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4858 u72 72) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1416,(R Z5463 u127 127),Z1416,Z1416⟩,⟨(R u113 Z2519 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z164,(R Z3990 u72 72),Z164,Z164⟩,⟨Z1007,(R Z5001 u127 127),Z1007,Z1007⟩,⟨Z1628,(R (R (R Z5669 u60 60) u100 100) u124 124),Z1628,Z1628⟩,⟨(R Z2757 u38 38),(R (R Z7404 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4402 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1147 u94 94),Z5132,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z2084 45),Z6034,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z3195 126),Z7777,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z560,(R Z4740 u72 72),Z560,Z560⟩,⟨(R u93 Z1286 93),(R Z5302 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2255,Z6350,Z2255,Z2255⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z4905,Z922,Z922⟩,⟨Z1447,(R Z5516 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2553 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1027,(R (R Z5044 u60 60) u124 124),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5739 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2802,(R (R Z7431 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z485,Z4527,Z485,Z485⟩,⟨Z1180,(R (R Z5175 u60 60) u124 124),Z1180,Z1180⟩,⟨Z2162,(R (R Z6110 u16 16) u80 80),Z2162,Z2162⟩,Z3317⟩,⟨⟨(R Z586 u16 16),(R (R Z4767 u72 72) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1328,(R Z5335 u112 112),Z1328,Z1328⟩,⟨(R u45 Z2305 45),Z6438,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3505⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨Z962,(R Z4932 u112 112),Z962,Z962⟩,⟨(R u93 Z1489 93),(R Z5571 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2602 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4208,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u29 Z1044 29),(R Z5072 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R Z5842 u127 127),Z1789,Z1789⟩,⟨Z2893,(R (R Z7455 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z506,(R (R (R Z4580 u60 60) u100 100) u124 124),Z506,Z506⟩,⟨Z1204,Z5201,Z1204,Z1204⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,Z3352⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4796 u60 60) u72 72) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1356 u94 94),(R Z5402 u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6574,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,(R Z4962 u120 120),Z991,Z991⟩,⟨(R u29 Z1556 29),(R (R Z5612 u100 100) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2653 u60 60),(R (R Z7200 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4304 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1117,(R Z5101 u127 127),Z1117,Z1117⟩,⟨(R (R Z1894 u38 38) u39 39),Z5958,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u126 Z2979 126),(R (R Z7487 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z536,(R (R Z4707 u112 112) u127 127),Z536,Z536⟩,⟨Z1224,(R (R Z5232 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2229,(R (R Z6309 u16 16) u80 80),Z2229,Z2229⟩,Z3399⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R (R (R Z4823 u60 60) u72 72) u124 124),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1395,(R (R Z5428 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u49 Z2497 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z4865 u60 60) u72 72) u100 100) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1424,(R (R Z5491 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u49 Z2524 49),Z6811,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,(R Z4023 u72 72),Z175,Z175⟩,⟨Z1015,(R Z5008 u120 120),Z1015,Z1015⟩,⟨(R Z1632 u16 16),(R (R Z5695 u60 60) u124 124),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7411 u16 16) u80 80),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z459,(R (R Z4410 u60 60) u124 124),Z459,Z459⟩,⟨Z1155,Z5141,Z1155,Z1155⟩,⟨(R u109 Z2121 109),Z6050,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z564,(R (R Z4750 u72 72) u127 127),Z564,Z564⟩,⟨(R u93 Z1299 93),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2272,Z6366,Z2272,Z2272⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,Z4909,Z927,Z927⟩,⟨Z1456,(R Z5527 u112 112),Z1456,Z1456⟩,⟨(R u113 Z2557 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z4143,Z249,Z249⟩,⟨Z1031,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5746 u112 112) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u103 Z2829 103),(R (R Z7435 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z491,(R Z4540 u120 120),Z491,Z491⟩,⟨Z1186,(R (R Z5180 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2170,Z6130,Z2170,Z2170⟩,Z3321⟩,⟨⟨Z593,(R Z4771 u72 72),Z593,Z593⟩,⟨Z1335,(R Z5347 u112 112),Z1335,Z1335⟩,⟨(R u109 Z2324 109),Z6458,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,Z4940,Z970,Z970⟩,⟨(R u93 Z1494 93),(R (R Z5577 u112 112) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2612 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,(R Z4238 u120 120),Z300,Z300⟩,⟨(R u93 Z1076 93),(R Z5083 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1815 u100 100),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2927 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z510,(R (R Z4663 u60 60) u124 124),Z510,Z510⟩,⟨Z1210,(R Z5207 u127 127),Z1210,Z1210⟩,⟨Z2205,Z6238,Z2205,Z2205⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4801 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1368,(R Z5407 u127 127),Z1368,Z1368⟩,⟨(R (R Z2457 u16 16) u40 40),Z6590,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,(R Z4969 u100 100),Z995,Z995⟩,⟨(R u29 Z1566 29),(R Z5638 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7295 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z354,Z4319,Z354,Z354⟩,⟨Z1122,Z5108,Z1122,Z1122⟩,⟨(R u102 Z1969 102),Z5974,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2996 u124 124),Z7515,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z543,(R (R Z4718 u120 120) u127 127),Z543,Z543⟩,⟨Z1238,(R (R Z5255 u60 60) u124 124),Z1238,Z1238⟩,⟨Z2237,(R (R Z6321 u16 16) u80 80),Z2237,Z2237⟩,Z3418⟩,⟨⟨(R Z747 u16 16),(R Z4831 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1403,(R (R Z5440 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u113 Z2506 113),Z6736,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z772 u80 80),(R Z4842 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1409,(R (R Z5451 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u113 Z2512 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z147,Z3881,Z147,Z147⟩,⟨Z1000,(R (R Z4976 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u93 Z1581 93),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4354 u120 120),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1134,(R Z5114 u127 127),Z1134,Z1134⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5994,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z3045,Z7670,Z3045,Z3045⟩⟩,⟨⟨Z548,(R (R (R Z4728 u60 60) u124 124) u127 127),Z548,Z548⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2242,(R (R Z6338 u16 16) u80 80),Z2242,Z2242⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,(R (R Z4890 u72 72) u120 120),Z904,Z904⟩,⟨(R Z1437 u60 60),(R (R Z5499 u112 112) u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2530 49),Z6841,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1020,(R (R (R Z5018 u60 60) u100 100) u124 124),Z1020,Z1020⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5702 u60 60) u120 120) u124 124),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u102 Z2779 102),(R (R Z7417 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z472,(R Z4455 u120 120),Z472,Z472⟩,⟨Z1170,(R Z5150 u100 100),Z1170,Z1170⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,Z3235⟩,⟨⟨Z573,(R Z4755 u72 72),Z573,Z573⟩,⟨Z1315,Z5320,Z1315,Z1315⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6402,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z4917 u120 120),Z934,Z934⟩,⟨(R u29 Z1468 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2578 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z261,(R (R Z4178 u60 60) u124 124),Z261,Z261⟩,⟨Z1036,Z5059,Z1036,Z1036⟩,⟨(R u102 Z1756 102),(R (R (R Z5771 u60 60) u100 100) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2847,(R (R Z7442 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z499,(R Z4550 u127 127),Z499,Z499⟩,⟨Z1196,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1196,Z1196⟩,⟨Z2178,Z6154,Z2178,Z2178⟩,Z3327⟩,⟨⟨Z601,(R (R (R Z4781 u60 60) u72 72) u124 124),Z601,Z601⟩,⟨Z1343,(R (R Z5370 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2382,Z6510,Z2382,Z2382⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3818,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z983,(R Z4948 u120 120),Z983,Z983⟩,⟨(R u29 Z1503 29),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2628,Z7111,Z2628,Z2628⟩⟩,⟨⟨Z317,(R Z4250 u127 127),Z317,Z317⟩,⟨Z1095,Z5090,Z1095,Z1095⟩,⟨Z1827,(R (R Z5859 u120 120) u127 127),Z1827,Z1827⟩,⟨Z2946,(R (R Z7473 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z517,(R (R Z4694 u112 112) u120 120),Z517,Z517⟩,⟨Z1215,(R Z5218 u120 120),Z1215,Z1215⟩,⟨Z2217,Z6278,Z2217,Z2217⟩,Z3384⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4810 u60 60) u72 72) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1380,(R (R Z5414 u120 120) u127 127),Z1380,Z1380⟩,⟨(R u49 Z2490 49),Z6654,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4849 u72 72) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1413,(R Z5459 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2516 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z160,Z3885,Z160,Z160⟩,⟨Z1004,(R Z4990 u127 127),Z1004,Z1004⟩,⟨(R u93 Z1593 93),(R Z5658 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2734,(R (R Z7399 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),(R Z4366 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1143 u94 94),(R (R Z5124 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u103 Z2022 103),Z6018,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z3049 u124 124),Z7748,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z556,(R Z4737 u72 72),Z556,Z556⟩,⟨(R u29 Z1260 29),(R Z5298 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2249,(R (R Z6345 u16 16) u80 80),Z2249,Z2249⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R (R (R Z4900 u72 72) u120 120) u127 127),Z908,Z908⟩,⟨Z1442,(R (R Z5505 u120 120) u127 127),Z1442,Z1442⟩,⟨(R u113 Z2550 113),Z6863,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4104 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R Z5041 u127 127),Z1024,Z1024⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5733 u112 112),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2791,(R (R Z7427 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z478,(R (R Z4504 u60 60) u124 124),Z478,Z478⟩,⟨Z1177,Z5172,Z1177,Z1177⟩,⟨Z2158,Z6090,Z2158,Z2158⟩,Z3274⟩,⟨⟨Z580,(R Z4761 u72 72),Z580,Z580⟩,⟨Z1323,(R (R Z5324 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u45 Z2300 45),Z6426,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z4927 u100 100),Z958,Z958⟩,⟨(R u29 Z1476 29),Z5566,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2588 49),Z7056,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,(R Z4187 u127 127),Z281,Z281⟩,⟨Z1040,(R Z5068 u112 112),Z1040,Z1040⟩,⟨(R Z1786 u39 39),(R (R (R Z5785 u100 100) u120 120) u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2864 u40 40),(R (R Z7447 u16 16) u80 80),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z503,(R Z4568 u100 100),Z503,Z503⟩,⟨Z1200,Z5196,Z1200,Z1200⟩,⟨(R Z2185 u110 110),Z6182,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3337⟩,⟨⟨Z611,(R (R Z4789 u72 72) u100 100),Z611,Z611⟩,⟨Z1353,Z5397,Z1353,Z1353⟩,⟨(R u45 Z2394 45),Z6546,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z4955,Z988,Z988⟩,⟨Z1553,(R (R Z5605 u60 60) u124 124),Z1553,Z1553⟩,⟨(R Z2650 u60 60),(R (R Z7190 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4265,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1111,(R Z5097 u112 112),Z1111,Z1111⟩,⟨Z1834,(R (R (R (R Z5867 u60 60) u112 112) u124 124) u127 127),Z1834,Z1834⟩,⟨(R Z2970 u60 60),(R (R Z7484 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z524,(R (R (R Z4699 u60 60) u112 112) u124 124),Z524,Z524⟩,⟨Z1219,Z5229,Z1219,Z1219⟩,⟨Z2223,(R (R Z6302 u16 16) u80 80),Z2223,Z2223⟩,Z3394⟩,⟨⟨Z696,(R (R Z4816 u72 72) u100 100),Z696,Z696⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨(R u49 Z2494 49),Z6690,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4861 u72 72) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1418,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1418,Z1418⟩,⟨(R u113 Z2520 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z165,(R Z4006 u72 72),Z165,Z165⟩,⟨Z1008,(R Z5002 u100 100),Z1008,Z1008⟩,⟨(R Z1629 u16 16),(R (R Z5690 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2758 u38 38) u62 62),(R (R Z7405 u16 16) u80 80),(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4405 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1148,(R Z5133 u112 112),Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z6038,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 (R (R Z3206 u94 94) u125 125) 126),Z7818,(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩,⟨⟨Z561,(R Z4744 u72 72),Z561,Z561⟩,⟨(R u93 Z1287 93),(R (R Z5303 u112 112) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2257,Z6354,Z2257,Z2257⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z4906,Z923,Z923⟩,⟨Z1450,(R Z5517 u120 120),Z1450,Z1450⟩,⟨(R u113 Z2554 113),Z6894,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4123,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1028,(R (R Z5047 u112 112) u120 120),Z1028,Z1028⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5740 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2805,(R (R Z7432 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z486,(R Z4534 u112 112),Z486,Z486⟩,⟨Z1181,(R Z5177 u127 127),Z1181,Z1181⟩,⟨Z2164,Z6114,Z2164,Z2164⟩,Z3318⟩,⟨⟨(R Z588 u16 16),(R Z4768 u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1329,(R Z5336 u120 120),Z1329,Z1329⟩,⟨(R u45 Z2312 45),Z6446,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z967,(R (R Z4934 u60 60) u124 124),Z967,Z967⟩,⟨(R u93 Z1490 93),(R Z5573 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2603 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4216 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1050 29),Z5076,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1791 u39 39),(R (R Z5843 u112 112) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2895 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z507,(R (R Z4588 u100 100) u127 127),Z507,Z507⟩,⟨Z1205,(R Z5203 u112 112),Z1205,Z1205⟩,⟨Z2197,Z6210,Z2197,Z2197⟩,Z3353⟩,⟨⟨(R Z617 u80 80),(R (R Z4798 u72 72) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1358 u94 94),(R Z5403 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R (R Z4963 u60 60) u124 124),Z992,Z992⟩,⟨(R u29 Z1557 29),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2654 u60 60),(R (R Z7201 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4312 u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1118,Z5103,Z1118,Z1118⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5962,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u126 Z2989 126),(R (R Z7488 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z539,(R (R (R Z4710 u60 60) u120 120) u124 124),Z539,Z539⟩,⟨Z1228,(R Z5242 u112 112),Z1228,Z1228⟩,⟨Z2230,(R (R Z6310 u16 16) u80 80),Z2230,Z2230⟩,Z3412⟩,⟨⟨Z724,(R (R Z4825 u72 72) u127 127),Z724,Z724⟩,⟨Z1400,Z5432,Z1400,Z1400⟩,⟨(R u49 Z2500 49),Z6724,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R (R Z4867 u72 72) u100 100) u127 127),Z883,Z883⟩,⟨Z1425,(R Z5493 u127 127),Z1425,Z1425⟩,⟨(R u49 Z2525 49),Z6818,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,(R (R Z4030 u72 72) u112 112),Z181,Z181⟩,⟨Z1016,(R (R Z5009 u60 60) u124 124),Z1016,Z1016⟩,⟨Z1637,(R Z5697 u127 127),Z1637,Z1637⟩,⟨(R u126 Z2769 126),(R (R Z7412 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z460,(R (R Z4412 u60 60) u124 124),Z460,Z460⟩,⟨Z1158,(R Z5143 u112 112),Z1158,Z1158⟩,⟨(R u109 Z2122 109),Z6054,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3216⟩,⟨⟨Z565,(R Z4751 u72 72),Z565,Z565⟩,⟨Z1304,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1304,Z1304⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6374,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,Z4910,Z930,Z930⟩,⟨(R Z1462 u124 124),(R (R Z5529 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2558 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z250,(R Z4152 u100 100),Z250,Z250⟩,⟨Z1032,(R (R Z5053 u120 120) u127 127),Z1032,Z1032⟩,⟨Z1712,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1712,Z1712⟩,⟨(R u103 Z2832 103),(R (R Z7437 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z492,(R (R Z4541 u60 60) u124 124),Z492,Z492⟩,⟨Z1190,(R Z5182 u127 127),Z1190,Z1190⟩,⟨Z2171,Z6134,Z2171,Z2171⟩,Z3323⟩,⟨⟨Z594,(R Z4773 u72 72),Z594,Z594⟩,⟨Z1336,Z5357,Z1336,Z1336⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z6470,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,(R Z4942 u100 100),Z972,Z972⟩,⟨(R u93 Z1496 93),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2613 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z302,(R Z4240 u120 120),Z302,Z302⟩,⟨(R u93 Z1077 93),(R Z5084 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,(R (R Z5849 u120 120) u127 127),Z1820,Z1820⟩,⟨(R u113 Z2928 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z511,(R (R Z4664 u60 60) u124 124),Z511,Z511⟩,⟨Z1211,Z5208,Z1211,Z1211⟩,⟨Z2209,Z6246,Z2209,Z2209⟩,Z3373⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4802 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1370,(R (R Z5408 u112 112) u120 120),Z1370,Z1370⟩,⟨(R Z2458 u16 16),Z6594,(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,Z4972,Z996,Z996⟩,⟨(R u29 Z1567 29),(R Z5639 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7296 u16 16) u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z356,Z4326,Z356,Z356⟩,⟨Z1124,Z5109,Z1124,Z1124⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5978,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2999,Z7546,Z2999,Z2999⟩⟩,⟨⟨Z544,(R (R Z4719 u120 120) u127 127),Z544,Z544⟩,⟨(R Z1248 u72 72),Z5261,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2238,(R (R Z6322 u16 16) u80 80),Z2238,Z2238⟩,Z3422⟩,⟨⟨(R Z748 u16 16),(R (R Z4834 u72 72) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1404,(R Z5442 u127 127),Z1404,Z1404⟩,⟨(R u113 Z2507 113),Z6741,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3637,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z773 u80 80),(R (R Z4845 u72 72) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1410,(R Z5453 u127 127),Z1410,Z1410⟩,⟨(R u113 Z2513 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z148,Z3882,Z148,Z148⟩,⟨Z1001,(R Z4981 u100 100),Z1001,Z1001⟩,⟨(R u93 Z1582 93),(R (R Z5646 u112 112) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2714 113),Z7336,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4357 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1137,Z5116,Z1137,Z1137⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6006,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7672,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R Z4733 u72 72),Z550,Z550⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5276 u100 100) u127 127),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2243,(R (R Z6341 u16 16) u80 80),Z2243,Z2243⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,(R (R (R Z4891 u60 60) u72 72) u124 124),Z905,Z905⟩,⟨(R Z1438 u60 60),(R (R (R Z5500 u60 60) u112 112) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R (R Z4040 u60 60) u72 72) u124 124),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1021,(R Z5037 u112 112),Z1021,Z1021⟩,⟨(R Z1654 u94 94),(R (R (R Z5706 u60 60) u124 124) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 (R u102 Z2780 102) 126),(R (R Z7421 u16 16) u80 80),(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z475,(R (R Z4460 u60 60) u124 124),Z475,Z475⟩,⟨Z1172,(R (R Z5153 u100 100) u120 120),Z1172,Z1172⟩,⟨Z2152,Z6078,Z2152,Z2152⟩,Z3264⟩,⟨⟨Z574,(R Z4756 u72 72),Z574,Z574⟩,⟨Z1316,Z5321,Z1316,Z1316⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6406,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,(R (R Z4918 u60 60) u124 124),Z936,Z936⟩,⟨(R u29 Z1470 29),(R Z5541 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2579 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z264,(R (R Z4179 u60 60) u124 124),Z264,Z264⟩,⟨Z1037,Z5062,Z1037,Z1037⟩,⟨(R u102 Z1757 102),(R (R (R Z5776 u60 60) u100 100) u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2851,(R (R Z7443 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z500,(R Z4551 u127 127),Z500,Z500⟩,⟨Z1197,(R (R Z5189 u120 120) u127 127),Z1197,Z1197⟩,⟨Z2182,Z6170,Z2182,Z2182⟩,Z3328⟩,⟨⟨Z605,(R (R Z4783 u72 72) u127 127),Z605,Z605⟩,⟨Z1347,(R Z5375 u100 100),Z1347,Z1347⟩,⟨(R u45 Z2383 45),Z6518,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z984,(R (R Z4949 u60 60) u124 124),Z984,Z984⟩,⟨(R u29 Z1505 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2635,Z7112,Z2635,Z2635⟩⟩,⟨⟨Z321,(R Z4251 u127 127),Z321,Z321⟩,⟨Z1098,Z5091,Z1098,Z1098⟩,⟨Z1828,(R (R (R Z5861 u60 60) u124 124) u127 127),Z1828,Z1828⟩,⟨Z2956,(R (R Z7475 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z518,(R (R Z4696 u112 112) u120 120),Z518,Z518⟩,⟨Z1216,(R (R Z5219 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2219,Z6282,Z2219,Z2219⟩,Z3385⟩,⟨⟨(R Z693 u16 16),(R (R Z4812 u72 72) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1381,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1381,Z1381⟩,⟨(R u49 Z2491 49),Z6658,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4855 u72 72) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1414,(R Z5460 u120 120),Z1414,Z1414⟩,⟨(R u113 Z2517 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z162,Z3886,Z162,Z162⟩,⟨Z1005,(R Z4997 u112 112),Z1005,Z1005⟩,⟨Z1606,(R (R Z5660 u60 60) u124 124),Z1606,Z1606⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R Z7400 u16 16) u80 80),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4368 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1145 u94 94),Z5127,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6022,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7750,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R Z4738 u72 72),Z557,Z557⟩,⟨(R u29 Z1261 29),(R Z5299 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2251,(R (R Z6346 u16 16) u80 80),Z2251,Z2251⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R (R (R Z4902 u60 60) u72 72) u124 124) u127 127),Z920,Z920⟩,⟨Z1444,(R (R (R Z5507 u60 60) u124 124) u127 127),Z1444,Z1444⟩,⟨(R u113 Z2551 113),Z6864,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4111 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,(R Z5042 u112 112),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5735 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2794,(R (R Z7428 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z482,(R Z4512 u127 127),Z482,Z482⟩,⟨Z1178,(R Z5173 u112 112),Z1178,Z1178⟩,⟨Z2159,Z6094,Z2159,Z2159⟩,Z3284⟩,⟨⟨Z581,(R (R Z4764 u72 72) u120 120),Z581,Z581⟩,⟨Z1325,(R Z5330 u100 100),Z1325,Z1325⟩,⟨(R u45 Z2301 45),Z6430,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z959,Z4930,Z959,Z959⟩,⟨(R u29 Z1477 29),(R Z5567 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2589 49),Z7057,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4192,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1041,(R Z5069 u120 120),Z1041,Z1041⟩,⟨(R Z1787 u39 39),(R (R (R (R Z5787 u60 60) u100 100) u124 124) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2865 u40 40),(R (R Z7451 u16 16) u80 80),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z504,(R (R Z4576 u100 100) u120 120),Z504,Z504⟩,⟨Z1201,Z5197,Z1201,Z1201⟩,⟨(R Z2187 u110 110),Z6186,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3339⟩,⟨⟨(R Z612 u80 80),(R Z4792 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1354 u94 94),(R Z5398 u112 112),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2395 45),Z6550,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,Z4959,Z989,Z989⟩,⟨(R u29 Z1554 29),(R Z5607 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2651,(R (R Z7191 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z342 103),(R Z4274 u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1114,(R Z5098 u120 120),Z1114,Z1114⟩,⟨Z1838,(R (R (R (R Z5870 u60 60) u120 120) u124 124) u127 127),Z1838,Z1838⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7485 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z525,(R (R (R Z4700 u60 60) u112 112) u124 124),Z525,Z525⟩,⟨Z1220,(R Z5230 u112 112),Z1220,Z1220⟩,⟨Z2224,(R (R Z6303 u16 16) u80 80),Z2224,Z2224⟩,Z3395⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R Z4819 u72 72),(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨Z1391,(R Z5426 u112 112),Z1391,Z1391⟩,⟨(R u49 Z2495 49),Z6698,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4863 u72 72) u100 100) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1419,Z5488,Z1419,Z1419⟩,⟨(R u113 Z2521 113),Z6799,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z166,(R (R Z4010 u72 72) u100 100),Z166,Z166⟩,⟨Z1009,Z5005,Z1009,Z1009⟩,⟨(R Z1630 u16 16),(R Z5693 u112 112),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2759 u38 38) u62 62),(R (R Z7409 u16 16) u80 80),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4406 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1152,(R (R Z5135 u60 60) u124 124),Z1152,Z1152⟩,⟨(R u109 Z2115 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7819,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z562,(R (R Z4747 u72 72) u120 120),Z562,Z562⟩,⟨(R u93 Z1292 93),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2260,Z6358,Z2260,Z2260⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,Z4907,Z924,Z924⟩,⟨Z1451,(R (R Z5518 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u113 Z2555 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4126,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1029,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5743 u112 112) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2810 u39 39),(R (R Z7433 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z488,(R Z4536 u112 112),Z488,Z488⟩,⟨Z1182,(R Z5178 u112 112),Z1182,Z1182⟩,⟨Z2165,Z6118,Z2165,Z2165⟩,Z3319⟩,⟨⟨(R Z590 u16 16),(R Z4769 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1330,(R Z5339 u127 127),Z1330,Z1330⟩,⟨(R u109 Z2318 109),Z6450,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z968,(R Z4936 u127 127),Z968,Z968⟩,⟨(R u93 Z1491 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2604 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4234 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1065,Z5077,Z1065,Z1065⟩,⟨(R u103 Z1808 103),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2902 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z508,Z4652,Z508,Z508⟩,⟨Z1207,(R Z5204 u120 120),Z1207,Z1207⟩,⟨Z2198,Z6218,Z2198,Z2198⟩,Z3357⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4799 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1359 u94 94),(R Z5404 u120 120),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6582,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R Z4965 u127 127),Z993,Z993⟩,⟨(R u29 Z1564 29),(R Z5633 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7277,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4314,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1119,Z5104,Z1119,Z1119⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5966,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u126 Z2990 126),Z7505,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z541,(R (R (R Z4711 u60 60) u120 120) u124 124),Z541,Z541⟩,⟨Z1229,(R (R Z5244 u60 60) u124 124),Z1229,Z1229⟩,⟨Z2232,(R (R Z6311 u16 16) u80 80),Z2232,Z2232⟩,Z3413⟩,⟨⟨(R Z745 u16 16),(R Z4827 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1401,(R Z5438 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2502 49),Z6732,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R (R Z4885 u72 72) u120 120),Z894,Z894⟩,⟨Z1427,(R Z5495 u120 120),Z1427,Z1427⟩,⟨(R u49 Z2526 49),Z6822,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z4031 u72 72) u112 112),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1017,(R Z5011 u127 127),Z1017,Z1017⟩,⟨Z1639,(R (R Z5698 u112 112) u120 120),Z1639,Z1639⟩,⟨(R u102 Z2770 102),(R (R Z7413 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z465,(R Z4418 u127 127),Z465,Z465⟩,⟨Z1166,(R Z5144 u120 120),Z1166,Z1166⟩,⟨Z2133,Z6058,Z2133,Z2133⟩,Z3232⟩,⟨⟨Z567,(R Z4752 u72 72),Z567,Z567⟩,⟨Z1307,Z5313,Z1307,Z1307⟩,⟨(R (R Z2290 u100 100) u112 112),Z6378,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R Z4911 u100 100),Z931,Z931⟩,⟨(R Z1463 u124 124),(R Z5532 u100 100),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2575,(R (R Z6935 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z255,Z4164,Z255,Z255⟩,⟨Z1033,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1033,Z1033⟩,⟨(R Z1735 u38 38),(R (R Z5749 u120 120) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7438 u16 16) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z496,(R (R Z4542 u60 60) u124 124),Z496,Z496⟩,⟨Z1193,(R (R Z5183 u112 112) u120 120),Z1193,Z1193⟩,⟨Z2172,Z6142,Z2172,Z2172⟩,Z3324⟩,⟨⟨Z595,(R (R Z4774 u72 72) u100 100),Z595,Z595⟩,⟨Z1337,(R Z5358 u112 112),Z1337,Z1337⟩,⟨(R u45 Z2330 45),Z6474,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3810,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z4945,Z979,Z979⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5580 u112 112) u127 127),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u113 Z2614 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z305,(R (R Z4242 u60 60) u124 124),Z305,Z305⟩,⟨(R u93 Z1082 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2934 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4683 u60 60) u124 124),Z512,Z512⟩,⟨Z1212,Z5211,Z1212,Z1212⟩,⟨Z2210,Z6254,Z2210,Z2210⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4803 u72 72) u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1374,(R (R (R Z5409 u60 60) u112 112) u124 124),Z1374,Z1374⟩,⟨(R (R Z2459 u16 16) u40 40),Z6598,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,Z3569⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨Z997,Z4973,Z997,Z997⟩,⟨(R u29 Z1568 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7298 u16 16) u80 80),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z359,(R Z4332 u100 100),Z359,Z359⟩,⟨Z1125,(R Z5110 u112 112),Z1125,Z1125⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5982,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z3011,Z7567,Z3011,Z3011⟩⟩,⟨⟨Z545,(R (R Z4720 u120 120) u127 127),Z545,Z545⟩,⟨(R Z1249 u120 120),(R Z5263 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2239,(R (R Z6326 u16 16) u80 80),Z2239,Z2239⟩,Z3424⟩,⟨⟨Z767,(R (R (R Z4835 u60 60) u72 72) u124 124),Z767,Z767⟩,⟨Z1406,Z5443,Z1406,Z1406⟩,⟨(R u113 Z2509 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29088 ok29088)
