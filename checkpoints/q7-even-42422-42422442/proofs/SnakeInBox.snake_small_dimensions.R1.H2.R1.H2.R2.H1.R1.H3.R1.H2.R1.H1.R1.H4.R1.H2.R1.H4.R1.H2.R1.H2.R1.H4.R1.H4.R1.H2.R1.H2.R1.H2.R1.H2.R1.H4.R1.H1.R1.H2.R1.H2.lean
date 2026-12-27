import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s29455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 9002758786880050085908) (lf 57349)) (node (lf 31338296188937) (lf 7822104113566684741648) (lf 1108019656671526992) (lf 31338296188937)) (node (lf 4362543157) (lf 7822284274044454305838) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1130512371275055172) (lf 1663131) (lf 1663131))) (node (node (lf 7305658333200028598407) (lf 3408225) (lf 9076680872263355498518) (lf 7305658333200028598407)) (node (lf 53328528777233) (lf 963849493550907408) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575607) (lf 7896125303430559924288) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 8559955857719852957704) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 107212585271320) (lf 1108015258624950304) (lf 9961448974183116652550)) (node (lf 11745452171) (lf 711654511487467548) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1130537656016338952) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 1008905283517022260) (lf 9076861025044543668262) (lf 29139004465157)) (node (lf 16308953267) (lf 8264952079822667284510) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 138004279394336) (lf 16309215443) (lf 16309215443)) (node (lf 3195139) (lf 6051198666989325418510) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3359035) (lf 891794095449096212) (lf 1597575)) (node (lf 12416393353) (lf 6420178585559972954128) (lf 12416393353) (lf 12416393353)) (node (lf 499763) (lf 7379517383576880857140) (lf 499763) (lf 499763)) (node (lf 14832804045) (lf 1130534361642156102) (lf 14832804045) (lf 14832804045))) (node (node (lf 900803497552822404) (lf 3342703) (lf 882795691481792544) (lf 900803497552822404)) (node (lf 3557138469) (lf 711652312464211992) (lf 3557138469) (lf 3557138469)) (node (lf 12953551032) (lf 954873080487510088) (lf 12953551032) (lf 12953551032)) (node (lf 15638257831) (lf 891787497707929608) (lf 15638257831) (lf 15638257831))) (node (node (lf 6420178585566483398790) (lf 954848888547205148) (lf 1044925280483147812) (lf 6420178585566483398790)) (node (lf 130303739125925) (lf 7084360458003596869660) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 137998105182220) (lf 128106595131529) (lf 128106595131529)) (node (lf 134706416615636) (lf 6051198665889813790732) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117110136348821) (lf 954870336271843392) (lf 129749620490288) (lf 117110136348821)) (node (lf 101716973625493) (lf 918821193724297246) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 1044925283906158628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326217) (lf 7305649321597894688782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3260743) (lf 82468741054486) (lf 4630814725)) (node (lf 846763051944411276) (lf 7084333429808762830864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 954862085371232308) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1130538761970434152) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932933) (lf 3408255) (lf 107756703318048) (lf 42333143932933)) (node (lf 1035927981061849222) (lf 7822230218754297856024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 963886876946251860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 747672308155727880) (lf 15906726059) (lf 15906726059))) (node (node (lf 44532435656717) (lf 918821190502998046) (lf 8560181053094384680996) (lf 44532435656717)) (node (lf 61026049777679) (lf 864776898684125212) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 85222083657748) (lf 112713566560397) (lf 112713566560397)) (node (lf 1112522164304265398) (lf 6125057699778824273932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546404981246148614) (lf 954875284275494988) (lf 1044936275599687736) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 7822230229749414133804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255881) (lf 1062940781927301158) (lf 15101255881) (lf 15101255881)) (node (lf 3375385) (lf 9002902898769591320590) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 9076545764274534137878) (lf 4764803079)) (node (lf 999903581552459918) (lf 7822284257551779889168) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107741) (lf 900819989354315830) (lf 8389107741) (lf 8389107741)) (node (lf 1925315) (lf 639585916024897544) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 79173159247888) (lf 107757508788256) (lf 112711552868493)) (node (lf 7046897701) (lf 900803496814116888) (lf 7046897701) (lf 7046897701)) (node (lf 12027736542807803314182) (lf 85221278351368) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1648386740300103782) (lf 7231952413996934955016) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9731948680) (lf 963864889196724268) (lf 1044926379994775590) (lf 9731948680)) (node (lf 26941189365777) (lf 963856090620674076) (lf 26941189365777) (lf 26941189365777)) (node (lf 130855441318030) (lf 882790749182656534) (lf 130855441318030) (lf 130855441318030)) (node (lf 2056427) (lf 8560117989505461846028) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 123153624596515) (lf 9076843027138708570180) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 8265096202707324796972) (lf 135801968320663) (lf 135801968320663)) (node (lf 680011) (lf 138004547862576) (lf 680011) (lf 680011)) (node (lf 3522847) (lf 882786895388737556) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 90119) (lf 3375413) (lf 1062930883168043028) (lf 90119)) (node (lf 10330428896601853558792) (lf 6346382602065745772560) (lf 9076897092324469669996) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 7822320302841473335342) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 1130531062973005892) (lf 6510321741) (lf 6510321741))) (node (node (lf 40133852274697) (lf 3195235) (lf 9076689879462610255894) (lf 40133852274697)) (node (lf 53330676293657) (lf 5829873772398985314328) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 954868682440998976) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 675614714117668872) (lf 1892455) (lf 1892455))) (node (node (lf 9731956875) (lf 711654507528044572) (lf 6789149506826970382372) (lf 9731956875)) (node (lf 26941055131685) (lf 7895981168451274506268) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 85221546655756) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007157) (lf 1098953083654373384) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 864791188510081078) (lf 1044936275599491120) (lf 86321931657363)) (node (lf 64324987412517) (lf 7379562407478526738462) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 138005219033120) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293443) (lf 8781325797102559870990) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1044916484390387732) (lf 1335443)) (node (lf 1286299) (lf 7526983229984559317008) (lf 1286299) (lf 1286299)) (node (lf 1007679) (lf 7527136372163099492404) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 138004279394384) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3449251) (lf 1062939679260966944) (lf 9597722763)) (node (lf 125906229436549) (lf 7527046284777389129752) (lf 125906229436549) (lf 125906229436549)) (node (lf 614467) (lf 1008916276016054344) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1098953083653980168) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 85770229014556) (lf 1107975676205858852) (lf 26939175854093)) (node (lf 130303739076749) (lf 8264952078723155656732) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 1071941932861472780) (lf 5167996939) (lf 5167996939)) (node (lf 134705476960436) (lf 7305586270103599759372) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7822230220957885309074) (lf 105561438314560) (lf 1108015258624950320) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 954849990877544478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134471) (lf 91269867372582) (lf 14430134471) (lf 14430134471)) (node (lf 3162383) (lf 9076536752677232869390) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 738672805482364950) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 783705508321542160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 1008905281033994292) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 5239505895649074839560) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136398098436) (lf 702640711203520528) (lf 129749620228128) (lf 81000834017453136398098436)) (node (lf 2617548809) (lf 7084369463003828371480) (lf 2617548809) (lf 2617548809)) (node (lf 125908377247941) (lf 1008923972597448790) (lf 125908377247941) (lf 125908377247941)) (node (lf 68726792233005) (lf 747672310303211528) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398537) (lf 963877533244899358) (lf 1062939679261327396) (lf 44533509398537)) (node (lf 96218744414351) (lf 7896107269240841109532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464516) (lf 891797948303196180) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913337) (lf 7305649320498383061004) (lf 7986913337) (lf 7986913337))) (node (node (lf 87421443301511) (lf 112161125810252) (lf 9076861034940148318264) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 7527136367765052981292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101239449) (lf 1130537658029604902) (lf 15101239449) (lf 15101239449)) (node (lf 3490073) (lf 1107963581578215438) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 1071939182068629526) (lf 4764917767)) (node (lf 35736342749213) (lf 7527172381168909221904) (lf 35736342749213) (lf 35736342749213)) (node (lf 12685058221) (lf 918834387998048310) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 6789041405042750504968) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 774708756306296856) (lf 1107993268392067104) (lf 112711552966797)) (node (lf 7046832137) (lf 954846692342661144) (lf 7046832137) (lf 7046832137)) (node (lf 15503794375) (lf 882790748243132424) (lf 15503794375) (lf 15503794375)) (node (lf 16040943791) (lf 8707691939896383438856) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 7231952430489609371686) (lf 10134659219)) (node (lf 4362477613) (lf 7084324430306089467934) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 1044920335768289302) (lf 53331750395977) (lf 53331750395977)) (node (lf 115457101795695841518534718) (lf 8560181039900245147660) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026205551489900678) (lf 123156242088032) (lf 1062958370958999622) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 1008900882853265452) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 135250333057072) (lf 1810643) (lf 1810643)) (node (lf 3326245) (lf 1098959680723746836) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 828743700665794580) (lf 1106053)) (node (lf 101715094462613) (lf 7084252365015470014480) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 918829989817319470) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 1130534361507938372) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432583) (lf 3195245) (lf 8707908120375079010326) (lf 84122371432583)) (node (lf 87046201075363972919787536) (lf 7379400274593406222360) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362543137) (lf 1008911877969543232) (lf 4362543137) (lf 4362543137)) (node (lf 7047274535) (lf 8707538817509052563464) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 864776894858919964) (lf 8560036937906308562980) (lf 96217938927759)) (node (lf 59926672416805) (lf 6641611578635998052380) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 85221546786828) (lf 13490512069) (lf 13490512069)) (node (lf 8389566549) (lf 9076842994153359736840) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670547) (lf 1008906383028650038) (lf 891820483057057840) (lf 117108525670547)) (node (lf 64324987297813) (lf 8265006123018195828766) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 137999715532836) (lf 14295916741) (lf 14295916741)) (node (lf 3449251) (lf 78070694543374) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3195205) (lf 9003056024455457079316) (lf 872488965)) (node (lf 1286173) (lf 711647914417700880) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 7527172400960118521908) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 134150821412944) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3391869) (lf 882796790993436704) (lf 13624270987)) (node (lf 1026919682161262724) (lf 7084333434206809341976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 954875279510765644) (lf 1663171) (lf 1663171)) (node (lf 860263) (lf 6789140484234552836104) (lf 860263) (lf 860263))) (node (node (lf 44531361898505) (lf 774708756708950046) (lf 8560118002699601379364) (lf 44531361898505)) (node (lf 1062944631225090188) (lf 7379517370382741323804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 828747553117241358) (lf 1663115) (lf 1663115)) (node (lf 7986798679) (lf 76969035431948) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 107215269642304) (lf 882806687403638840) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1008893186406088734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650887) (lf 1130504672680280102) (lf 16577650887) (lf 16577650887)) (node (lf 3375377) (lf 78070694674446) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 738672807629848598) (lf 11074183301)) (node (lf 86441664234464075638292494) (lf 7822230214356251344912) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4362575925) (lf 7822284278442500816950) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 7231754255613330292744) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 878296495001272336) (lf 882806686598234144) (lf 95118293049483)) (node (lf 7046832167) (lf 7379562404179991855128) (lf 7046832167) (lf 7046832167)) (node (lf 8412634141899923931268) (lf 698134917183275016) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726093) (lf 828737101985349640) (lf 15906726093) (lf 15906726093))) (node (node (lf 82209907429036952849072140) (lf 86869874860062) (lf 8707908128071660404772) (lf 82209907429036952849072140)) (node (lf 131404458746023) (lf 7822338307344378200092) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 1130531059751780372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958569) (lf 8560036924712169029644) (lf 958569) (lf 958569))) (node (node (lf 118207768879239) (lf 116559172304980) (lf 9002902928456405270596) (lf 118207768879239)) (node (lf 105015777091735) (lf 7896107278036934131756) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159665344664) (lf 138001863180336) (lf 123159665344664) (lf 123159665344664)) (node (lf 3473693) (lf 675621311187435540) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 7305739397988488773654) (lf 11208302727)) (node (lf 53328528793625) (lf 7822338300747308433424) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 1008906380545622070) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 9002650693891923230728) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 900803493190197272) (lf 1098987168514752544) (lf 7527046286980976582794)) (node (lf 10920940896786177097736) (lf 1008889887871205400) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 15503777927) (lf 85221278613512) (lf 15503777927) (lf 15503777927)) (node (lf 16040960233) (lf 882780299124572168) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161436819) (lf 1008901984982138926) (lf 8560172046994641551398) (lf 14161436819)) (node (lf 11215908654132681342992) (lf 774706005648179230) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1513262256791060552) (lf 137999849668640) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1040481) (lf 1062926485121794060) (lf 1040481) (lf 1040481))) (node (node (lf 13745439023113) (lf 8456732739) (lf 9003056051943247773766) (lf 13745439023113)) (node (lf 3825655861) (lf 7379508373079091216430) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130512370469748792) (lf 1827027) (lf 1827027)) (node (lf 3309863) (lf 7231862348601457147924) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7305793440084505690132) (lf 1597573)) (node (lf 12416393367) (lf 8264843985735028801552) (lf 12416393367) (lf 12416393367)) (node (lf 105565532897460) (lf 963865986225324078) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 1044943975603830854) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187435657) (lf 3162479) (lf 9076897045045469675542) (lf 110511187435657)) (node (lf 1368227) (lf 7084261376612771282968) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 8265060189303468556360) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 747672307484590088) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 900827138327379996) (lf 828752495148138532) (lf 10671480971)) (node (lf 90673421238059478307651620) (lf 7895990175650529263644) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13490512009) (lf 1130511268005314572) (lf 13490512009) (lf 13490512009)) (node (lf 7852433461) (lf 6051171644292049518604) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 107214598553654) (lf 1107993268392067120) (lf 117108525703317)) (node (lf 93091568025198314593222676) (lf 7896107270340352737310) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 891802896575283236) (lf 134704470204565) (lf 134704470204565)) (node (lf 3383707) (lf 6125057700878335901710) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 9076897043945958047764) (lf 1409392645)) (node (lf 85837127663781805736280084) (lf 7527046280379342618640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564851) (lf 900818889976905780) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1130533264412213352) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143932939) (lf 3506557) (lf 1071947978161569824) (lf 42333143932939)) (node (lf 100617059360903) (lf 783709906502271000) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412128261) (lf 1008918475039309900) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108541542600) (lf 8560027915313891016712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 18143082815497) (lf 878301993499017246) (lf 8560172045895129923620) (lf 18143082815497)) (node (lf 1433647) (lf 7527136358968959959068) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1062934733740933134) (lf 59928820162573) (lf 59928820162573)) (node (lf 135805189939383) (lf 1044912086343483404) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832446984211) (lf 954873077803057219) (lf 891813886658396216) (lf 47832446984211)) (node (lf 65424767508519) (lf 7895990184446622285868) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 91269867634726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277077) (lf 882783597659455502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3342673) (lf 747680004737122326) (lf 1105927)) (node (lf 105014031999119) (lf 819734305340571664) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074909) (lf 864791192469504054) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 8707493781512778776584) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 918841536031588368) (lf 1062950674377408544) (lf 95117487743109)) (node (lf 3825606693) (lf 864774699795087384) (lf 3825606693) (lf 3825606693)) (node (lf 56630687899719) (lf 738675560167014408) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 1044909887320358920) (lf 15906480301) (lf 15906480301))) (node (node (lf 79724123619464) (lf 819749701120606252) (lf 9076897052742051069988) (lf 79724123619464)) (node (lf 1071952929991475342) (lf 918820094346887196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14966907023) (lf 82471626735638) (lf 14966907023) (lf 14966907023)) (node (lf 1693418338862825528) (lf 1044912086343614476) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118209782145171) (lf 116561319805012) (lf 1098986069003206724) (lf 118209782145171)) (node (lf 135802102669463) (lf 7896125292435443646508) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 16844980272) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 9076473705580984451092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 7305793441184017317910) (lf 13355835527)) (node (lf 18143888220177) (lf 8265096187314162008080) (lf 18143888220177) (lf 18143888220177)) (node (lf 8523341879) (lf 8265042170506912530496) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 666607514862911496) (lf 15638241477) (lf 15638241477))) (node (node (lf 25839664226315) (lf 954870333587488792) (lf 134148203872288) (lf 25839664226315)) (node (lf 7181033515) (lf 7822131141761518780444) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 1062934733338279944) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949928) (lf 9076680864566774104072) (lf 1949928) (lf 1949928))) (node (node (lf 46731190509587) (lf 864790088998453300) (lf 9076689888258703278118) (lf 46731190509587)) (node (lf 12282405043) (lf 6715425577628246376478) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 138001863180320) (lf 5839167571) (lf 5839167571)) (node (lf 8389402689) (lf 9076842996352382992396) (lf 8389402689) (lf 8389402689))) (node (node (lf 31337759301641) (lf 6346364587667236257808) (lf 1099005860212703312) (lf 31337759301641)) (node (lf 4362543159) (lf 7896026214343152943150) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 1130531062167699512) (lf 1728715) (lf 1728715)) (node (lf 3522857) (lf 9002749779680795328532) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 90117) (lf 3408175) (lf 882786895388868628) (lf 90117)) (node (lf 84626873552489231146975240) (lf 684626316519211024) (lf 9076861061328427384936) (lf 84626873552489231146975240)) (node (lf 4362543157) (lf 8265006131814288850990) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956932425629850) (lf 107762542051396) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1122313) (lf 3473761) (lf 891795194960723990) (lf 1122313)) (node (lf 53330676293661) (lf 1008885489690476560) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 918839885421969472) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 8707529810309797806088) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879765196806) (lf 89620399243288) (lf 1108016358136594464) (lf 9961448981879765196806)) (node (lf 15772016811) (lf 7084324429206577840156) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 1130538755527983112) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577880243) (lf 9076689871766028861448) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509573) (lf 98966986260532) (lf 9076897053841562697766) (lf 46731190509573)) (node (lf 16308920467) (lf 810734802667208734) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 138004547862560) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 6124994650483552600078) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3391803) (lf 8560181044298291658772) (lf 1204363)) (node (lf 828746454143238280) (lf 6641539514444890226704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 7527091336166825705524) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 1130537660177088582) (lf 14832803997) (lf 14832803997))) (node (node (lf 900803498022609030) (lf 3482023) (lf 891802890870751264) (lf 900803498022609030)) (node (lf 88255274414894044026257412) (lf 6420241640352802766872) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 954873080621727816) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 74772159660040) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 954870333855924252) (lf 1062939679261065252) (lf 1187857)) (node (lf 130303739125901) (lf 7379508363183486566428) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012041) (lf 1044920335097200652) (lf 15638012041) (lf 15638012041)) (node (lf 134706416615604) (lf 666609713886167052) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 117110136283269) (lf 963875879145463872) (lf 134148203872304) (lf 117110136283269)) (node (lf 134702591025317) (lf 918821193858514974) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996332616565440534) (lf 1062939682415673380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3178765) (lf 738668409583337486) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 1062931982679539734) (lf 9463472261)) (node (lf 990878240020267148) (lf 7527055287578597376016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 954862085505450036) (lf 1466523) (lf 1466523)) (node (lf 6510223393) (lf 1108015261108060268) (lf 6510223393) (lf 6510223393))) (node (node (lf 42334217805837) (lf 3441023) (lf 108856349163552) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 8264952076524132401176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943859833552900) (lf 1008922873085821012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943787) (lf 6789149491433807593480) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 918841536971112478) (lf 9002902910864219226148) (lf 44533509398541)) (node (lf 91276186993368266130636814) (lf 864776898818342940) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 828747553519894548) (lf 130306960629957) (lf 130306960629957)) (node (lf 135805122822326) (lf 738667307924226060) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 87421443301523) (lf 963882483530252364) (lf 1098979471933440056) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 8264952087519248678956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101255833) (lf 1130533259983028262) (lf 15101255833) (lf 15101255833)) (node (lf 3408153) (lf 1044913185855504398) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 828744798566744086) (lf 1543626759)) (node (lf 8191210140077751713934) (lf 8265006115321614434320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559221) (lf 900819989488533558) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 6051171642093026263048) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049477) (lf 107212048400400) (lf 1044942872669356064) (lf 95118293049477)) (node (lf 7046733833) (lf 918817895189413912) (lf 7046733833) (lf 7046733833)) (node (lf 98531217821732469624815622) (lf 137997836484616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1648378493627318318) (lf 7305739390291907379208) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9731932296) (lf 1008900885470511148) (lf 1062940778772693030) (lf 9731932296)) (node (lf 4362477615) (lf 1008892086760243228) (lf 4362477615) (lf 4362477615)) (node (lf 130856783528078) (lf 1130511268676403222) (lf 130856783528078) (lf 130856783528078)) (node (lf 8389566573) (lf 9002839847275296391180) (lf 8389566573) (lf 8389566573))) (node (node (lf 7895918115861830975622) (lf 123156242071648) (lf 9076861041537218084932) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 8265105209906579554348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007699) (lf 130852286480432) (lf 1007699) (lf 1007699)) (node (lf 3178785) (lf 891794094777696276) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 1098959680723877908) (lf 155659)) (node (lf 10330428900450345598984) (lf 6420169578360718196752) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532537) (lf 7896107279136445759534) (lf 532537) (lf 532537)) (node (lf 8389402717) (lf 1062957274601717828) (lf 8389402717) (lf 8389402717))) (node (node (lf 4899086345) (lf 3309923) (lf 1044917583902015510) (lf 4899086345)) (node (lf 53330676293649) (lf 6346382606463792283672) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819226783) (lf 8265105220901695832128) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 7231799291609604079624) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 7231871364596804927524) (lf 87420906365063)) (node (lf 26941055131661) (lf 8264916049926136627228) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101424440460528091144) (lf 137998104789004) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7852679253) (lf 1107960283043332104) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516071190675) (lf 918841538581725238) (lf 1062950674377408560) (lf 99516071190675)) (node (lf 31339638464533) (lf 7527136360068471586846) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879364) (lf 747687708499165220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3318163) (lf 738668406630514702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1098959680724140052) (lf 1597587)) (node (lf 1302683) (lf 7822131135164449013776) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 7822284277342989189172) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 129752774836304) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3187075) (lf 1098968476816801824) (lf 11476770955)) (node (lf 810742502000967812) (lf 8264916047727113371672) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 1008916276150272072) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1107960283042938888) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 107212853706780) (lf 7231952429390097743908) (lf 44531361898509)) (node (lf 130304812884109) (lf 810733703155580956) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679563) (lf 1098963530625744908) (lf 1679563) (lf 1679563)) (node (lf 2023543) (lf 9076473701182937939980) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 107215269625920) (lf 1108016358136594480) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 963857189998084126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 91267719888934) (lf 14430134423) (lf 14430134423)) (node (lf 3211535) (lf 747675606690611214) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3539273) (lf 6789140491931134230550) (lf 10000375941)) (node (lf 1302559) (lf 783705508455759888) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 98964503232564) (lf 2056347) (lf 2056347)) (node (lf 843811) (lf 630578716770140168) (lf 843811) (lf 843811))) (node (node (lf 86321394720907) (lf 878287698908119056) (lf 130849266073632) (lf 86321394720907)) (node (lf 7046750245) (lf 8264961083723387158552) (lf 7046750245) (lf 7046750245)) (node (lf 117111747289221) (lf 1008923972731666518) (lf 117111747289221) (lf 117111747289221)) (node (lf 13429788191944845590604) (lf 8560036922513145774088) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 44533509529617) (lf 89620801880094) (lf 1071946878650286116) (lf 44533509529617)) (node (lf 131403384971431) (lf 8265042150715703230492) (lf 131403384971431) (lf 131403384971431)) (node (lf 990904631520952460) (lf 85222083919892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974953) (lf 738667310071709708) (lf 974953) (lf 974953))) (node (node (lf 100615985504407) (lf 112158642372675) (lf 891820483728162884) (lf 100615985504407)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295834777) (lf 101165472088112) (lf 14295834777) (lf 14295834777)) (node (lf 3375389) (lf 9076861011850404134926) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 1098960780235505686) (lf 4765048839)) (node (lf 53328528793629) (lf 8265042144118633463824) (lf 53328528793629) (lf 53328528793629)) (node (lf 12685058205) (lf 8265105215404137693238) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 639585919246123016) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 783715955561054232) (lf 108857020432416) (lf 6346382602072256233604)) (node (lf 7046897673) (lf 963853891463200792) (lf 7046897673) (lf 7046897673)) (node (lf 13490512007) (lf 1130511267736879112) (lf 13490512007) (lf 13490512007)) (node (lf 1958119) (lf 9002839845076273135624) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 7305739406784581795878) (lf 12013707411)) (node (lf 3288702993) (lf 7527046288075924013086) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 1130531059885998102) (lf 44535388905489) (lf 44535388905489)) (node (lf 1040509) (lf 8707754992490189996044) (lf 1040509) (lf 1040509))) (node (node (lf 7896026205551422750854) (lf 123153758814275) (lf 1098987168514834502) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 1008900882987483180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 138005219033136) (lf 1810635) (lf 1810635)) (node (lf 3211559) (lf 1107966880112705556) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 8707691946493453205524) (lf 1138821)) (node (lf 10268893333) (lf 7379400270195359711248) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 918829989951537198) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 1130537660042870852) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499207) (lf 3244397) (lf 9003056025554968707094) (lf 110510650499207)) (node (lf 303139) (lf 8264843990133075312664) (lf 303139) (lf 303139)) (node (lf 4362477601) (lf 1008911878103760960) (lf 4362477601) (lf 4362477601)) (node (lf 7986864231) (lf 9002686722688942260232) (lf 7986864231) (lf 7986864231))) (node (node (lf 10671497359) (lf 878307490923020316) (lf 8707610890496253411364) (lf 10671497359)) (node (lf 59926672416781) (lf 7084333436405832597532) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 137998104920076) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389566517) (lf 9076861008551869251592) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 100066497888310) (lf 107757508788272) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 864777998195752990) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416773) (lf 828752501791981604) (lf 16443416773) (lf 16443416773)) (node (lf 3482023) (lf 1071934784021987342) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 9076843000750429503508) (lf 1409359877)) (node (lf 18143888187405) (lf 6420241635954756255760) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548459) (lf 7822320306140008218676) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 138005084799056) (lf 8523603999) (lf 8523603999))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 91264834125856) (lf 7453250302387237781643)) (node (lf 8412526040113556504708) (lf 7379481339386699038744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 954875279644983372) (lf 1728707) (lf 1728707)) (node (lf 860233) (lf 7231862342004387381256) (lf 860233) (lf 860233))) (node (node (lf 26940249612303) (lf 783715955963707422) (lf 9076626836764408348708) (lf 26940249612303)) (node (lf 1062952877763674252) (lf 7896026204447548293148) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 85221681266702) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 828739301008474124) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238650343447) (lf 918844280247222307) (lf 8560172056890246201400) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 86869875327006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430036119) (lf 882796796832153638) (lf 14430036119) (lf 14430036119)) (node (lf 3408145) (lf 1098956382188994574) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 8560027923010472411158) (lf 13221666949)) (node (lf 86441664369572614550798358) (lf 8264952072126085890064) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362575917) (lf 7896071254737473241142) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 7305541231908302716936) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 810737552788455440) (lf 891813885987192864) (lf 112710479093899)) (node (lf 3825524745) (lf 7822284261949826400280) (lf 3825524745) (lf 3825524745)) (node (lf 8412670170696942895236) (lf 698136016694919176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726061) (lf 882780298319101960) (lf 15906726061) (lf 15906726061))) (node (node (lf 82209907429036952849072136) (lf 107212987940894) (lf 9003056033251550101540) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 7896125283639350624284) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097415308) (lf 1062934734143586324) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958521) (lf 9002758782482003574796) (lf 958521) (lf 958521))) (node (node (lf 118209782161559) (lf 116556554731587) (lf 9076689904751377694788) (lf 118209782161559)) (node (lf 135802505339063) (lf 900814491796176940) (lf 135802505339063) (lf 135802505339063)) (node (lf 117661972889752) (lf 108862053597232) (lf 117661972889752) (lf 117661972889752)) (node (lf 3490077) (lf 675621313334919188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 828744800177422358) (lf 13355786375)) (node (lf 35736342749201) (lf 8265060158517142978576) (lf 35736342749201) (lf 35736342749201)) (node (lf 4362592287) (lf 100064014860342) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 9076437670186895654920) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 918817891968114712) (lf 1107994367903711264) (lf 7527046286980775231620)) (node (lf 1400875) (lf 83571340443672) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 137997836746760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15973843176) (lf 8560172030501967134728) (lf 15973843176) (lf 15973843176))) (node (node (lf 7748434236364146507923) (lf 95668451377198) (lf 9002893904764476096550) (lf 7748434236364146507923)) (node (lf 1466419) (lf 7084333437505344225310) (lf 1466419) (lf 1466419)) (node (lf 1513254010118275088) (lf 10402267168) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1040449) (lf 1098955282677628940) (lf 1040449) (lf 1040449))) (node (node (lf 31337759301653) (lf 13087260796) (lf 9076843028238220197958) (lf 31337759301653)) (node (lf 31339772813337) (lf 7084369475098456277038) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 101165472284728) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 7305649324896429572116) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 882786896194338836) (lf 1138823)) (node (lf 101715094446217) (lf 702640715028725776) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040857240) (lf 1008901982364893230) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101305045) (lf 1130531063107223622) (lf 15101305045) (lf 15101305045))) (node (node (lf 684626317392527492) (lf 3211631) (lf 747687700647411744) (lf 684626317392527492)) (node (lf 1400995) (lf 7379409281792660979736) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 918844283468480584) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 74770012176392) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 918820090991370268) (lf 882795691481890852) (lf 96217938911367)) (node (lf 90673421238059478307651596) (lf 8264925057125391384604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 891797947766325260) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727329169461) (lf 639588116121894924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 918839882200670272) (lf 108857020432432) (lf 99516071190661)) (node (lf 101716973740197) (lf 900806795214782494) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 738668407435853838) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 738672804677025814) (lf 2483134469)) (node (lf 85837127663781805736280076) (lf 7822194185559232315408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564843) (lf 7822338320538517733428) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1071984265065775208) (lf 1827031) (lf 1827031))) (node (node (lf 24740957921293) (lf 3539325) (lf 1098969576328445984) (lf 24740957921293)) (node (lf 819750800901554310) (lf 7084360455804573614104) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943860034904130) (lf 1008918475173527628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449976939) (lf 8707601867903835865096) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 864777994370547742) (lf 9002893903664964468772) (lf 26939175837705)) (node (lf 26941189316623) (lf 7822284264148849655836) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 738675560972320788) (lf 59928551661581) (lf 59928551661581)) (node (lf 135805928259798) (lf 1062926485121400844) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371463) (lf 109959484866627) (lf 8560181064089500958776) (lf 47830836371463)) (node (lf 65424767508503) (lf 8264925065921484406828) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101255893) (lf 137999850012710) (lf 15101255893) (lf 15101255893)) (node (lf 3162391) (lf 8707745986390446866446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 7305658333195195957270) (lf 1006706695)) (node (lf 855771350710796430) (lf 819734305474789392) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107765) (lf 7527172402059630149686) (lf 8389107765) (lf 8389107765)) (node (lf 1892547) (lf 9076428662987640897544) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787525) (lf 954842291477438480) (lf 1098979471933243424) (lf 112709673787525)) (node (lf 3288637449) (lf 7822320290746845429784) (lf 3288637449) (lf 3288637449)) (node (lf 47833655336967) (lf 1130493675550572552) (lf 47833655336967) (lf 47833655336967)) (node (lf 1067481769849749676) (lf 1062924286098276360) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724123619464) (lf 918828892922937388) (lf 828753594659766310) (lf 79724123619464)) (node (lf 1071961176664260750) (lf 954848891231698972) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040648847) (lf 137998775877654) (lf 16040648847) (lf 16040648847)) (node (lf 1024123) (lf 1098955282677366796) (lf 1024123) (lf 1024123))) (node (node (lf 100615985488007) (lf 117658683932758) (lf 1107993268392165444) (lf 100615985488007)) (node (lf 100617327796375) (lf 8265060173910305767468) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 127553751547952) (lf 761939) (lf 761939)) (node (lf 3440927) (lf 738671705165398036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 882787995705966614) (lf 11208417415)) (node (lf 35736342732825) (lf 954842294161932304) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228243487) (lf 900825486912454720) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 7231790284410349322248) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 963853888912908312) (lf 135247849717792) (lf 25840603766799)) (node (lf 11745468587) (lf 7895918118056491204636) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 1130533257969762312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1933544) (lf 891787498379329544) (lf 1933544) (lf 1933544))) (node (node (lf 29139004497941) (lf 954862087988478004) (lf 1044926379995037734) (lf 29139004497941)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 108862053597216) (lf 14430150867) (lf 14430150867)) (node (lf 794689) (lf 9003074034455920082956) (lf 794689) (lf 794689))) (node (node (lf 18143619751945) (lf 6641512492847125954576) (lf 1108013059601662032) (lf 18143619751945)) (node (lf 3825655833) (lf 8264961095818015064110) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 1062950677531951160) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 7231871355800711905300) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 81369229557780) (lf 155653)) (node (lf 10330320810210796666888) (lf 684626316653428752) (lf 9076897090125446414440) (lf 10330320810210796666888)) (node (lf 3825639449) (lf 864786794288775214) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 138001863278660) (lf 1810525) (lf 1810525))) (node (node (lf 1140924423) (lf 3514795) (lf 8560181045397803286550) (lf 1140924423)) (node (lf 35736342700049) (lf 1008885489824694288) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575583) (lf 918839885556187200) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 9002677715489687502856) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 83571339976728) (lf 1108019656671526944) (lf 87420906365067)) (node (lf 8633859947400709554314) (lf 7379472334386467536924) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 698136016963354636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16309182643) (lf 1044909887320621064) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 98966986276916) (lf 882806686598234160) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7379517371482252951582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 130852286480416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3227907) (lf 675618012652552206) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3440955) (lf 9002902902068126203924) (lf 1335435)) (node (lf 237595) (lf 7084261372214724771856) (lf 237595) (lf 237595)) (node (lf 1007677) (lf 8264961099116549947444) (lf 1007677) (lf 1007677)) (node (lf 14832738461) (lf 1130538759688732742) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803498022609028) (lf 3252619) (lf 90165322481696) (lf 900803498022609028)) (node (lf 99517413499013) (lf 6641602569237720039448) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 963880279742267464) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1044909887320227848) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 1008895937198424092) (lf 1071946878650023972) (lf 9346855575561)) (node (lf 103915460010125) (lf 7527082315773431414812) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 1130531059214909452) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 134706416484532) (lf 666609716033650700) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 6641530511650192507012) (lf 105561438289955) (lf 135247849717808) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 8265096195010743402526) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 1071946881670430756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 8560027918612425900046) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 1107967979624333334) (lf 10000343173)) (node (lf 990895282651873428) (lf 7822203192758487072784) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 963869284625989684) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600452128) (lf 1130538762238869612) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 5369102368) (lf 81000833945388945089052676)) (node (lf 3288653861) (lf 810731504132325400) (lf 3288653861) (lf 3288653861)) (node (lf 117111747322053) (lf 1008922873220038740) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224444023324234301610) (lf 7231871349203642138632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26940249612297) (lf 954849988058832926) (lf 9076689887159191650340) (lf 26940249612297)) (node (lf 91277957943850287122169894) (lf 7527172387765978988572) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 882790749048438804) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 6789140486433576091660) (lf 974965) (lf 974965))) (node (node (lf 100615582834835) (lf 112158508154947) (lf 1107986671322398776) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 7379517379178834346028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430052505) (lf 1071947981182058534) (lf 14430052505) (lf 14430052505)) (node (lf 3424537) (lf 1062927584633421838) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 891795194289455126) (lf 2617368583)) (node (lf 18144022470681) (lf 864770301614358544) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559213) (lf 7822338321638029361206) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 6124958618387998687240) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093893) (lf 79173293465616) (lf 1062957271447273504) (lf 112710479093893)) (node (lf 3825606665) (lf 918817895323631640) (lf 3825606665) (lf 3825606665)) (node (lf 12027736550504384708614) (lf 828747552714588168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1648386740300070958) (lf 828737103596027912) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1204243) (lf 94568939749420) (lf 1098969576328527910) (lf 1204243)) (node (lf 3288719377) (lf 1008892086894460956) (lf 3288719377) (lf 3288719377)) (node (lf 130856783495310) (lf 891797948437413910) (lf 130856783495310) (lf 130856783495310)) (node (lf 114852565098911132447113276) (lf 9076626823570268815372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7896026205551489900690) (lf 123153624596547) (lf 9076897070334237114436) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 963864886579478572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 134150821412912) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244321) (lf 81369229426708) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 1107966880112836628) (lf 286739)) (node (lf 10330428900450345582600) (lf 6641530507245635469328) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543129) (lf 900815591307804718) (lf 4362543129) (lf 4362543129)) (node (lf 6510321693) (lf 1130533261996294212) (lf 6510321693) (lf 6510321693))) (node (node (lf 4899151881) (lf 3342691) (lf 1062931982679932950) (lf 4899151881)) (node (lf 87045020344130017658339344) (lf 6420169582758764707864) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35737953509409) (lf 963875881695756352) (lf 35737953509409) (lf 35737953509409)) (node (lf 7986815079) (lf 7305586267904576503816) (lf 7986815079) (lf 7986815079))) (node (node (lf 96216999387271) (lf 774708756574732316) (lf 7305658340891777351716) (lf 96216999387271)) (node (lf 59926672416811) (lf 774704906136551452) (lf 59926672416811) (lf 59926672416811)) (node (lf 12101532526851584983048) (lf 738675560435449868) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7852679221) (lf 8707908112678497615880) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108257235091) (lf 954863182198366262) (lf 1098979471933243440) (lf 117108257235091)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 90170355744804) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3326211) (lf 747675606019473422) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 1107966880113098772) (lf 7158066364012550996100)) (node (lf 1269907) (lf 8264852992934283558928) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 8265006135112823734324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338079) (lf 138004547862608) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3219847) (lf 1107975676205760544) (lf 13624254603)) (node (lf 1026919682631049378) (lf 774702707113295896) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 109959619510344) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 18143082831881) (lf 85770363232284) (lf 7305739405685070168100) (lf 18143082831881)) (node (lf 846771849111306380) (lf 810733703289798684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 85221680873486) (lf 13758980235) (lf 13758980235)) (node (lf 8523800663) (lf 738667307118886924) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 105564056043584) (lf 1108019656671526960) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 963857190132301854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038151) (lf 137999849750566) (lf 14967038151) (lf 14967038151)) (node (lf 3244303) (lf 6789149494732342476814) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 7231862349700968775702) (lf 11074117765)) (node (lf 18144022421519) (lf 7084360451406527102992) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150015983770) (lf 7379562420672666271798) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 6124949611188743929864) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 711647910458277904) (lf 134148203610144) (lf 95117487743115)) (node (lf 3825606695) (lf 819738703387082776) (lf 3825606695) (lf 3825606695)) (node (lf 8412670172896167502018) (lf 117656200904790) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13429720636300764741676) (lf 8707610875103090622472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 82208726765350394861289480) (lf 86869740642334) (lf 1098968476817162276) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 900805695703154716) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062962225558880396) (lf 137998642053140) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974905) (lf 8560027917512914272268) (lf 974905) (lf 974905))) (node (node (lf 118208171548823) (lf 112163273293900) (lf 8560181070686570725444) (lf 118208171548823)) (node (lf 135802102669491) (lf 864785694777147436) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101141145) (lf 138001057775664) (lf 15101141145) (lf 15101141145)) (node (lf 3391773) (lf 9076897040647423164430) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3473751) (lf 1107967979624464406) (lf 9597689991)) (node (lf 18144022437905) (lf 900799098633388048) (lf 18144022437905) (lf 18144022437905)) (node (lf 12684992669) (lf 963870384137617462) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 8559928836122088685576) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 810737553325326360) (lf 1044943972181000224) (lf 7526974222789667537028)) (node (lf 10920724719606016802824) (lf 963853891597418520) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 15503909063) (lf 891797947497889800) (lf 15503909063) (lf 15503909063)) (node (lf 1958063) (lf 9076626821371245559816) (lf 1958063) (lf 1958063))) (node (node (lf 14161191059) (lf 954870335063883822) (lf 8560118003799113007142) (lf 14161191059)) (node (lf 35737416605713) (lf 7895981169550786134046) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 90170355646496) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523849825) (lf 9076689873965052117004) (lf 8523849825) (lf 8523849825))) (node (node (lf 1253401) (lf 123158389571680) (lf 1107994367903793222) (lf 1253401)) (node (lf 9076653868811560468630) (lf 94566456721452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 882806692436803640) (lf 2056413) (lf 2056413)) (node (lf 3227943) (lf 6125057704176870785044) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 9002839851673342902292) (lf 1204357)) (node (lf 101715094462601) (lf 7526974222785304559632) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 8265105211006091182126) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369933) (lf 1130538759554515012) (lf 8389369933) (lf 8389369933))) (node (node (lf 84122371432581) (lf 3309933) (lf 9076843001849941131286) (lf 84122371432581)) (node (lf 319523) (lf 702645113075236888) (lf 319523) (lf 319523)) (node (lf 96716463925156082222497824) (lf 105561572999232) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449927751) (lf 9076473698983914684424) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745239183) (lf 900809546141335580) (lf 9002758795676143108132) (lf 11745239183)) (node (lf 59926403915789) (lf 7379481341585722294300) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 828747552983023628) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564565) (lf 9076897037348888281096) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657349) (lf 100066497904694) (lf 1044942872669356080) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 864777998329970718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295802005) (lf 1130504672546062372) (lf 14295802005) (lf 14295802005)) (node (lf 3514795) (lf 1098956382188863502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 9003074038853966594068) (lf 2483101701)) (node (lf 85835946946058649289785356) (lf 7084324422609508073488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548443) (lf 7896107282434980642868) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 138005219033168) (lf 15101321431) (lf 15101321431))) (node (node (lf 1155085) (lf 3441021) (lf 1044926379994693664) (lf 1155085)) (node (lf 3691372583) (lf 8264925054926368129048) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 963882478765523020) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 7305649318299359805448) (lf 15638257865) (lf 15638257865))) (node (node (lf 44532435656719) (lf 810737553727979550) (lf 7305793448880598712356) (lf 44532435656719)) (node (lf 8707709974640019669132) (lf 819740902544556060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 137998239399950) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826975031351) (lf 882782497342226444) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836387863) (lf 918844280247222339) (lf 9002893914660080746552) (lf 47830836387863)) (node (lf 1499191) (lf 7084333445201925619756) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 1130511269750145062) (lf 16577650839) (lf 16577650839)) (node (lf 3457297) (lf 828740402130911246) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 9002749780780306956310) (lf 13221798021)) (node (lf 86441664369572614550798350) (lf 810727106085814288) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4362575901) (lf 8265006136212335362102) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 630578719991365640) (lf 1876131) (lf 1876131))) (node (node (lf 112711552835723) (lf 819734301515366416) (lf 101160438923296) (lf 112711552835723)) (node (lf 7046897703) (lf 8265006119719660945432) (lf 7046897703) (lf 7046897703)) (node (lf 8412670172895966150788) (lf 698140414741495816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 891787497708060680) (lf 15906676941) (lf 15906676941))) (node (node (lf 82209907429036952849055752) (lf 783720904101576748) (lf 9076843009546522525732) (lf 82209907429036952849055752)) (node (lf 855780147877691534) (lf 8265060165114212745244) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13624729743) (lf 1071941933398343700) (lf 13624729743) (lf 13624729743)) (node (lf 7852597305) (lf 828739301008605196) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615985488019) (lf 116561319788628) (lf 1044942872669454404) (lf 100615985488019)) (node (lf 101717107859607) (lf 900814491930394668) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159665246360) (lf 138001997414448) (lf 123159665246360) (lf 123159665246360)) (node (lf 3522845) (lf 8707538824106122330132) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 8707691947592964833302) (lf 10134610055)) (node (lf 53328528793617) (lf 918813497142902800) (lf 53328528793617) (lf 53328528793617)) (node (lf 4228309039) (lf 7822320312737077985344) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 666607513789169672) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980976582788) (lf 918841536568459288) (lf 127550328799264) (lf 7527046286980976582788)) (node (lf 3154485291) (lf 7084261378811794538524) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 1044920334828765192) (lf 1646665) (lf 1646665)) (node (lf 15973843176) (lf 8707745983091911983112) (lf 15973843176) (lf 15973843176))) (node (node (lf 1220629) (lf 95668451393582) (lf 9076680881059448520742) (lf 1220629)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791027728) (lf 101165472088096) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1024097) (lf 1107962482066587660) (lf 1024097) (lf 1024097))) (node (node (lf 18143619768329) (lf 5756068777307456864272) (lf 9076861042636729712710) (lf 18143619768329)) (node (lf 3825655861) (lf 7379517380278345973806) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 138001057972280) (lf 2056415) (lf 2056415)) (node (lf 3424553) (lf 738671708118220820) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 8560172037099036901396) (lf 1204359)) (node (lf 10268876937) (lf 702640715162943504) (lf 10268876937) (lf 10268876937)) (node (lf 105565532897432) (lf 1008901982499110958) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305037) (lf 1062958374113345606) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 90163174998048) (lf 7379382255801213173892)) (node (lf 1466531) (lf 8264852997332330070040) (lf 1466531) (lf 1466531)) (node (lf 12953567420) (lf 918844283602698312) (lf 12953567420) (lf 12953567420)) (node (lf 16577798375) (lf 828737101985218568) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 918841536836894748) (lf 891802890870849572) (lf 10671480967)) (node (lf 90673421238057828838834188) (lf 783712105391308828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 1130512367516958732) (lf 15638012101) (lf 15638012101)) (node (lf 134706483601589) (lf 639588118269378572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516339626117) (lf 918841539252813888) (lf 1044943972181000240) (lf 99516339626117)) (node (lf 101716973740181) (lf 900806795349000222) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 90170356006948) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 6789140487533087719438) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 747680004065984534) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 774698309066784784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 7896161325630509187124) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1130534363923857512) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143965709) (lf 3359103) (lf 1107976775717404704) (lf 42333143965709)) (node (lf 1035927981531652258) (lf 7379508360984463310872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926090784102505085681668) (lf 112158642765900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040960235) (lf 9002749773083725561864) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 878307491057238046) (lf 9076680879959936892964) (lf 44531361882121)) (node (lf 61026184060967) (lf 7896071240443822080028) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 747682760227078164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 135805928259766) (lf 1098955282677235724) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 47832447049751) (lf 109959619084355) (lf 9002902921859335503928) (lf 47832447049751)) (node (lf 30239992635415) (lf 7379508371979579588652) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150857) (lf 1044926383417786406) (lf 14430150857) (lf 14430150857)) (node (lf 3227927) (lf 891790796914212878) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 747680006884605974) (lf 1543577607)) (node (lf 999886538786652302) (lf 7379562399781945344016) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094009373) (lf 7822320307239519846454) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 5460875831733246869512) (lf 1892515) (lf 1892515))) (node (node (lf 95118293082253) (lf 954870333050617872) (lf 1107986671322202144) (lf 95118293082253)) (node (lf 7046832165) (lf 8265042148516679974936) (lf 7046832165) (lf 7046832165)) (node (lf 12027736550504451858498) (lf 747682759421771784) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1957999) (lf 1098953083654111240) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 918841537910636588) (lf 882796790993518630) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 954848891365916700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528134) (lf 738675561106538518) (lf 130856783528134) (lf 130856783528134)) (node (lf 1040507) (lf 1107962482066325516) (lf 1040507) (lf 1040507))) (node (node (lf 118209782210711) (lf 117656066375747) (lf 8707908145663846449220) (lf 118209782210711)) (node (lf 135801968418983) (lf 918828890305691692) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 138004279394352) (lf 778323) (lf 778323)) (node (lf 3473695) (lf 747678904554356756) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 8560172038198548529174) (lf 13355901063)) (node (lf 53328528777241) (lf 954842294296150032) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341871) (lf 900825487046672448) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 7305577260705321746440) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 89620399226904) (lf 1099005860212703264) (lf 81604190059559036492267526)) (node (lf 11611234443) (lf 8264852999531353325596) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 1071941932593037320) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986913395) (lf 8560181037701221892104) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 954862082686738484) (lf 8707908129171172032550) (lf 46731190542357)) (node (lf 16308936883) (lf 7379508364282998194206) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 10402529312) (lf 16309199059) (lf 16309199059)) (node (lf 3162371) (lf 9076861010750892507148) (lf 3162371) (lf 3162371))) (node (node (lf 31338296188949) (lf 7084234350616960499728) (lf 1099008059235991632) (lf 31338296188949)) (node (lf 466999) (lf 819750798149206062) (lf 466999) (lf 466999)) (node (lf 1728667) (lf 1071957876786708536) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 747678907372978196) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 1044916484390125588) (lf 286725)) (node (lf 10330428900450345598996) (lf 5829873768000938803216) (lf 9076870070726705397868) (lf 10330428900450345598996)) (node (lf 466997) (lf 7527172397661583638574) (lf 466997) (lf 466997)) (node (lf 6510321749) (lf 1044942876092203076) (lf 6510321749) (lf 6510321749))) (node (node (lf 1677860873) (lf 3162467) (lf 8707754997987748134934) (lf 1677860873)) (node (lf 53328528744465) (lf 79173293932560) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819292335) (lf 8265096213702441074752) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 675614713043927048) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 107212585287704) (lf 747687701318516772) (lf 96216999387275)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 698139315498287116) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224480056519836713138) (lf 1062924286098538504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 98964502765620) (lf 101160438923312) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 7527091324072197799966) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 135250333057056) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 675618014800035854) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3473723) (lf 9076689878363098628116) (lf 1597579)) (node (lf 253979) (lf 7379409277394614468624) (lf 253979) (lf 253979)) (node (lf 516147) (lf 7379562419573154644020) (lf 516147) (lf 516147)) (node (lf 1008927826794610844) (lf 127553751547984) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1006739467) (lf 3375481) (lf 1044925280483049504) (lf 1006739467)) (node (lf 125906229502117) (lf 6715389545532692463640) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 963880279876485192) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1062924286098145288) (lf 16040911015) (lf 16040911015))) (node (node (lf 18143082831885) (lf 89620667662364) (lf 1098968476816900132) (lf 18143082831885)) (node (lf 130304812884133) (lf 7822230220953321111580) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181279307) (lf 1062934733606715404) (lf 7181279307) (lf 7181279307)) (node (lf 1103514964915290292) (lf 6051207673089068548108) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822122132367603810436) (lf 105564056027200) (lf 1099005860212703280) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 954849990743326750) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248573974) (lf 1098968477287219236) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244301) (lf 9002749776382260445198) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 6125057705276382412822) (lf 11074084997)) (node (lf 990895282651873420) (lf 8264925050528321617936) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 1008905280899776564) (lf 1400987) (lf 1400987)) (node (lf 15101313244) (lf 1130538762775740532) (lf 15101313244) (lf 15101313244))) (node (node (lf 81000834017446539126980612) (lf 684626312694005776) (lf 127550328537120) (lf 81000834017446539126980612)) (node (lf 3825524773) (lf 810731504266543128) (lf 3825524773) (lf 3825524773)) (node (lf 125907840344261) (lf 116556689277012) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 7305658325498614562824) (lf 1941613) (lf 1941613))) (node (node (lf 44532435656713) (lf 954870333990141982) (lf 1044925280483409956) (lf 44532435656713)) (node (lf 91277957943850287122169870) (lf 7822320292945868685340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1130511268542185492) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913385) (lf 7231862344203410636812) (lf 7986913385) (lf 7986913385))) (node (node (lf 118207768879251) (lf 112163273277516) (lf 9003056044246666379320) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 7896026213243641315372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101239497) (lf 1098969578946330662) (lf 15101239497) (lf 15101239497)) (node (lf 3473689) (lf 1098956382189256718) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 82468741185558) (lf 4764852231)) (node (lf 18144022470673) (lf 864770301748576272) (lf 18144022470673) (lf 18144022470673)) (node (lf 12953559197) (lf 7896125297933001785398) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 639585917098639368) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835717) (lf 702645109250031640) (lf 1098986069003108384) (lf 112711552835717)) (node (lf 7046897713) (lf 954846692208443416) (lf 7046897713) (lf 7046897713)) (node (lf 14430052551) (lf 1130504670667014152) (lf 14430052551) (lf 14430052551)) (node (lf 1958123) (lf 8560117987306438590472) (lf 1958123) (lf 1958123))) (node (node (lf 1543675923) (lf 94568939765804) (lf 1107976775717486630) (lf 1543675923)) (node (lf 35737416622097) (lf 85770363699228) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978770662473870) (lf 85222218137622) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8523800687) (lf 882782498147827724) (lf 8523800687) (lf 8523800687))) (node (node (lf 7896026202252887867526) (lf 123158389555296) (lf 1044943972181082182) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 963864886713696300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 138005084799024) (lf 1827037) (lf 1827037)) (node (lf 3277089) (lf 1062930883167911956) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473717) (lf 7231952420594004721684) (lf 77978150488493595035746308)) (node (lf 84122774184073) (lf 6715317483540607893520) (lf 84122774184073) (lf 84122774184073)) (node (lf 466969) (lf 900815591442022446) (lf 466969) (lf 466969)) (node (lf 6241820749) (lf 1071964473856475204) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3178861) (lf 1107967979624726550) (lf 79791760533807327459983364)) (node (lf 87046200935750735069642768) (lf 7084252369413516525592) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362543153) (lf 963875881829974080) (lf 4362543153) (lf 4362543153)) (node (lf 7047274567) (lf 675614716265152520) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731956871) (lf 810737553593761820) (lf 747687703466000420) (lf 9731956871)) (node (lf 26941055082509) (lf 774704906270769180) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101532530700077023240) (lf 747682759690207244) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 68727329415253) (lf 9003056017858387312648) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516339626131) (lf 963877534855512118) (lf 1107986671322202160) (lf 99516339626131)) (node (lf 64325255864341) (lf 7896071241543333707806) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 90168208261156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3350935) (lf 78068547059726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3178821) (lf 8707908119275567382548) (lf 1089541)) (node (lf 1269899) (lf 711647914283483152) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 864790092823658548) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 138004682096720) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3375485) (lf 91262686642208) (lf 11476787339)) (node (lf 1026915284114751620) (lf 774702707247513624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 7896161338824648720460) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 738665108900970504) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 107212853723164) (lf 828752496758816804) (lf 26939175854089)) (node (lf 1062952877763674276) (lf 7084369465202851627036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1925323) (lf 85221681004558) (lf 1925323) (lf 1925323)) (node (lf 8523800631) (lf 747674506507845644) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309060) (lf 105561572532288) (lf 7305793459875714990136) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 1008893186271871006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038103) (lf 828753601303609382) (lf 14967038103) (lf 14967038103)) (node (lf 3260687) (lf 828740400520232974) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 7305649325995941199894) (lf 13221601413)) (node (lf 86440483642843358226989070) (lf 7379508356586416799760) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548349) (lf 7527136373262611120182) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 630578717843881992) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 878288798419763216) (lf 135247849455648) (lf 112709673787531)) (node (lf 3288653833) (lf 819738703521300504) (lf 3288653833) (lf 3288653833)) (node (lf 7822338331541218279556) (lf 123153759043680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429788191944442740780) (lf 9002758780282980319240) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 82209907356971112272592904) (lf 89620801896478) (lf 1107975676206120996) (lf 82209907356971112272592904)) (node (lf 105015105872015) (lf 900805695837372444) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097464460) (lf 1044920335634071572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986815033) (lf 9076536751577721241612) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615582834823) (lf 963886874261880899) (lf 8707755023276515573828) (lf 100615582834823)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159665344712) (lf 107762541953072) (lf 123159665344712) (lf 123159665344712)) (node (lf 3440925) (lf 6051207677487115059220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 7231952421693516349462) (lf 10134560903)) (node (lf 35736342749209) (lf 900799098767605776) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 1008906380411404342) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 8707502788712033533960) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 864774695835664408) (lf 1062958370958917664) (lf 7527046280383705464964)) (node (lf 10920940896786848202788) (lf 1008889887736987672) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14430036103) (lf 1130512367248523272) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 963865988708352046) (lf 9076626837863919976486) (lf 14161207443)) (node (lf 4362477585) (lf 8264916051025648255006) (lf 4362477585) (lf 4362477585)) (node (lf 53331750363153) (lf 91269867290656) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523849793) (lf 1044912086343876620) (lf 8523849793) (lf 8523849793))) (node (node (lf 18143619768341) (lf 10939777148) (lf 8707908146763358076998) (lf 18143619768341)) (node (lf 1515577) (lf 7084360467899201519662) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1130511270958104632) (lf 1810587) (lf 1810587)) (node (lf 3260711) (lf 738671705970737172) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 9076626827968315326484) (lf 1335429)) (node (lf 10268893321) (lf 7822122127965194256400) (lf 10268893321) (lf 10268893321)) (node (lf 106115288703129) (lf 963865986091106350) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241755165) (lf 138001997496390) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499205) (lf 3342701) (lf 9076861016248450646038) (lf 110510650499205)) (node (lf 1351843) (lf 702645113209454616) (lf 1351843) (lf 1351843)) (node (lf 106115624304824) (lf 7822338331533634011208) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798663) (lf 738665108095631368) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 900805692213452828) (lf 9076545771971115532324) (lf 96217938911371)) (node (lf 90671650296583557193433100) (lf 7822203199355556839452) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638012103) (lf 882790748511567884) (lf 15638012103) (lf 15638012103)) (node (lf 7852564533) (lf 639588115048153100) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339658901) (lf 100064014393398) (lf 1098986069003108400) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 7527172388865490616350) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 882795697320525860) (lf 16443416725) (lf 16443416725)) (node (lf 3547567) (lf 1107963581577822222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9076861015148939018260) (lf 4630585349)) (node (lf 85837127537679366701088780) (lf 7379472327789397770256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2056381) (lf 900818889842688052) (lf 2056381) (lf 2056381)) (node (lf 1843423) (lf 1062977065811017832) (lf 1843423) (lf 1843423))) (node (node (lf 24740957888523) (lf 3473789) (lf 1062940778772611104) (lf 24740957888523)) (node (lf 88859811120685952352403462) (lf 783709906368053272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 963882478899740748) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241481) (lf 738665111048454152) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398543) (lf 819744752982736926) (lf 882795692287361060) (lf 44533509398543)) (node (lf 1062952877763625100) (lf 7379562406379015110684) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 1044920335231418382) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805995245751) (lf 76971182915596) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447000599) (lf 918844288233209928) (lf 9076680890955053170744) (lf 47832447000599)) (node (lf 31339772698647) (lf 7527055302971760164908) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 9002839848374808018958) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 9076536757075279380502) (lf 7231862348606289805445)) (node (lf 86441664369572064459407374) (lf 810727106220032016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 864791192335286326) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 8559919828922833928200) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 878307490117713936) (lf 1044936275599491104) (lf 86321394720901)) (node (lf 7046750217) (lf 864774699660869656) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 85221278220296) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 74772159791112) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 9076861023945032040484) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 918820094212669468) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681615) (lf 1107970730417373204) (lf 16040681615) (lf 16040681615)) (node (lf 860217) (lf 76971183046668) (lf 860217) (lf 860217))) (node (node (lf 118208171532435) (lf 116556688949315) (lf 1062957271447371844) (lf 118208171532435)) (node (lf 135802102669479) (lf 7822338316140471222316) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159531028632) (lf 10402529328) (lf 123159531028632) (lf 123159531028632)) (node (lf 3359007) (lf 9002686729286012026900) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 9076626829067826954262) (lf 11208351879)) (node (lf 53330676293663) (lf 918813497277120528) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228309023) (lf 7896107289032050409536) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 6051198663690790535176) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 954846689523949592) (lf 129749620490272) (lf 1171471)) (node (lf 3154468875) (lf 7379409283991684235292) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453701) (lf 1130531058946473992) (lf 44535120453701) (lf 44535120453701)) (node (lf 1949932) (lf 9002893888271801679880) (lf 1949932) (lf 1949932))) (node (node (lf 29139004465171) (lf 819754099167117364) (lf 8560181054193896308774) (lf 29139004465171)) (node (lf 7717953587) (lf 8264925058224903012382) (lf 7717953587) (lf 7717953587)) (node (lf 12396644407632368042000) (lf 107762541953056) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1024065) (lf 9003056020057410568204) (lf 1024065) (lf 1024065))) (node (node (lf 31338296188951) (lf 5829855753602429288464) (lf 1062977062656868432) (lf 31338296188951)) (node (lf 4362543159) (lf 7527091332868290822190) (lf 4362543159) (lf 4362543159)) (node (lf 1826971) (lf 1044936279022436408) (lf 1826971) (lf 1826971)) (node (lf 3457321) (lf 8560027921910960783380) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 9002893894868871446548) (lf 1335431)) (node (lf 12416393365) (lf 6346391609265000529936) (lf 12416393365) (lf 12416393365)) (node (lf 105565532881048) (lf 95665968349230) (lf 105565532881048) (lf 105565532881048)) (node (lf 15101304989) (lf 1130533262130511942) (lf 15101304989) (lf 15101304989))) (node (node (lf 900799099506311300) (lf 3285391) (lf 828752495148040224) (lf 900799099506311300)) (node (lf 1351717) (lf 711652312329994264) (lf 1351717) (lf 1351717)) (node (lf 12953567416) (lf 7896161336625625464904) (lf 12953567416) (lf 12953567416)) (node (lf 15638257863) (lf 882780298318970888) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745353871) (lf 954852741669879836) (lf 90165322580004) (lf 11745353871)) (node (lf 95119232770189) (lf 783712105525526556) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 85221547048972) (lf 13490495625) (lf 13490495625)) (node (lf 134705544077493) (lf 666609712812425228) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117108525670533) (lf 954868679756505152) (lf 127550328799280) (lf 117108525670533)) (node (lf 103916265447589) (lf 7896125284738862252062) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 137999715794980) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 7231862345302922264590) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 82466593570838) (lf 4630683653)) (node (lf 103914386137229) (lf 774698309201002512) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056383) (lf 8265096207105371308084) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 1130537662458789992) (lf 1826975) (lf 1826975))) (node (node (lf 42334217707533) (lf 3383707) (lf 101158828245024) (lf 42334217707533)) (node (lf 1035923583015338118) (lf 7527082313574408159256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681079912863791333380) (lf 963886876812034132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 9076536749378697986056) (lf 15906726091) (lf 15906726091))) (node (node (lf 26940249612301) (lf 900806791724818462) (lf 891802891542118436) (lf 26940249612301)) (node (lf 61026184060943) (lf 8265006121918684200988) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939107644646129676) (lf 1130494775867523092) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805928128694) (lf 1107962482066194444) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84022336846697872777953286) (lf 954875276826345539) (lf 9076689898154307928120) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 7527082324569524437036) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150809) (lf 1130531060959739942) (lf 14430150809) (lf 14430150809)) (node (lf 3277079) (lf 8707754993589701623822) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 8781397859094644441110) (lf 2617319431)) (node (lf 999903581552459926) (lf 7527136352371890192400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107757) (lf 7896107283534492270646) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 5534662808028219293704) (lf 1990891) (lf 1990891))) (node (node (lf 112710479126669) (lf 89619862355984) (lf 891820483057057824) (lf 112710479126669)) (node (lf 3825508361) (lf 900803496679899160) (lf 3825508361) (lf 3825508361)) (node (lf 12027664485213765386246) (lf 1130494775062216712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 69826438291503) (lf 1107960283043069960) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731948684) (lf 954857689941966892) (lf 91264834207782) (lf 9731948684)) (node (lf 3288719405) (lf 963856090486456348) (lf 3288719405) (lf 3288719405)) (node (lf 122059348295822) (lf 85222217875478) (lf 122059348295822) (lf 122059348295822)) (node (lf 2056435) (lf 828739302619283468) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 117656200593475) (lf 9003056050843736145988) (lf 118209782145159)) (node (lf 105015642742935) (lf 918828890439909420) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007711) (lf 129752774836272) (lf 1007711) (lf 1007711)) (node (lf 3490079) (lf 81367081943060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8707745990788493377558) (lf 13356032135)) (node (lf 35736342732817) (lf 963849493416689680) (lf 35736342732817) (lf 35736342732817)) (node (lf 8523341855) (lf 7822338327135587500096) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 666607517010395144) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 83571205759000) (lf 1108013059601661984) (lf 9961376916589078724614)) (node (lf 15772000427) (lf 711654511353249820) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 8707754990291166740488) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 963869287243235380) (lf 9003056034351061729318) (lf 46732801155093)) (node (lf 12282388627) (lf 7822230222052832739358) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 127553751547936) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 9076897039547911536652) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 7379382255796850196496) (lf 1108015258624950352) (lf 31337759285257)) (node (lf 3825655833) (lf 7527136368864564609070) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 891820488761327684) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 8707610881700160389140) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p29455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e435c5345a55e023a41dc83b267f1a7c257851709e64c242d8933e907744fc99c912f10764d0e8879341859e447a99fd14d0e8a453a99ec83d258d20ee03084a705321a8493982c120a20f5c8a79311107622ac3cd806126524c54047533b804603ca99cc2e5223d4cde1eb82c0a64f12b499353358e9a453a999c7cd0fb14abe9578830835b08fc0d65331849a4292993c053264d4cbe3509272a65b161c2ca84c1226d4cae24690a4a65300bc01b80331fea44dc2ca84ad0cf24c9e28e84d2a64b16540d35323a49a20f2990c74b229d4c7e2f985488b5f16bc2d58602a63b42940a2911ea637197c390529b895e145494d5319801603fa989c4a500d213e42cf93112626070298bc6830b264a7290cc4ad24314c560fa90a4a6274bf442053118d2e167c271530f842e4c3603780a087d71aa403984f287d30fa421c83eaa617010c0ab92e0a61319dc35c5307914a1eb2982c6630cb24c0e2d984f2a603005400881e0a5ff00440f152fd913e1efa1d9c52301450ebe1d98431075d492e03f924a83d318dc32341e583d200740f252fba5f64bf485382df21ad4bf617182eb213d4bee7528e9d05c23a5a97cc297009a0aaa97bc40f08162aea394c52b0abd1c9639486510e4922de45b87ff91461ffa97ac7130e323222058c5650aba02c4090434785ea0d1a979c68705654bc605480eaa5df1bfc39143d3823200b21e6c3d3079a1132161c48909160b0a976c48707c54bae0b481e2a5d317d42af52d9890a126a968d2d125b23c7409f8fb0a5cf1af436d52e581520482971c63b0c054b8605480ee8e8748bc226870307091cfe39f86590e854b6e242849ca45708ac91586028323064496d52df85321aac16152598906496296ec5e70bd6157254ecc930ed63242549cad70ed62b620d7c1af15252066454881895274b74549826715394b76136827915f94b6e311920e95334b6c96e828b04ea2a6296ed2db153a09cc56a52db84da0a1c1428b9084c3122c13042478452091a544d2db050a09cc13f8a88a5b74b6c547826715314b6e136827915e94b6609981271ead4b5e05480eca5ab08bc11480eca5a715f4383529fa53e467a968c1350282052c78d52cf85360bf401652cd8906125a965c10f02c11dfe3bf883b09c14b2600f8666a58f1a64270c4a709c14b162fb855ea587129c03584e2a5830de422652bf828e04e47b74e6d826a39b293bc21724ed4af602981a68f170a64353866689cb1fc43c5884309c94aee0b785ab0b094ae631b855ea56f1a9c03882bea56b0284051806d02bd4ace0369280a5634ac452a871114a14ac6389871914f54abe456879ca55b04fc7b94f3d82863cf2955d29710a54aa641d88ab0f3537ae3a38deaa54f1d1c71a52a58a1213f467752a38b164a8645a885f9152217a94fd1a30e8e469294ec4ad0a3e4a6e02484d28e03199c3af87010c054a6625284be89bb129c26e5297915620ea94ad295252e42d416290a6a52f0b74168909aa52b427486382cb215d4a4e2f786010a952bde59b8af704de2a42948cf5d02824692947c06f01394a3609c8147028a3d5a945c9f704d227f2944c06d00e6157a943c077250b01fc2af5283894a19ac28184bea5030bec0578120a4ff49fc0a181291f2149fe78b81371e6d03d60b481a681e303c400980f482a315b413a8150a437122490d527d8c4213142a5527b844e11dc0d9825284bf08ac12f52798b4a12863c887da835f0a1c1408275151106a60d48015035d127e14b80470d0a0e8c15840a5894210bc24f40a3814a0044051527780de028a3c1c053099d1e0600787830f011f1645487c4a4eb19e4266527385320f5416052718b6213ca1c0c381089949be310854ea4db014c0d5526b8046078a934c4ad052e015401645438cfe150c26651ab8c42180a3dbc8ad0f6d22664558898915f1a1c02a84d08fd321f441b478f8f1e1fa2059c22f01651f5e45787d68d1b1a2c34691aaa4cf1874932c52b0a9521fe43f87d6a4c71aac160526185320b0a92fc16903c14976236819890ff22fc43f525b833e0644016525985f60d6a0ccc6230331495e2ad90ea84c318fc115811f04c149161149244a4ab0a6435682c2a4a7119c24e52518c3a152a921c8330f4f22943d348358452490a3dcc835113e1ee2449c8a51125493e37f872090271b645f447978f2e204a926c8ad1061492e35682c090cf22fc43352498f9a22023fec8b30ff922be45f88ae90df221443747918f2221aa923c86f110a2072922c6252487119c123522d88ca48b2074c62501d1490640688a90f9d48fe40688a9116948f617d8356a477193c39e48b98f2a22e291cc6a30e7948de5378267173948d62328496a467105c3d9523181ca091a917c29b053a1132916c2fb06651e4e3c987b502a11f3645987cca45705bc12f480b9166202a914c5790b1d489e2bc85a4a44b0de4911c2fb08d21132910c2250c3208e290fc46b032e483a3ccc79910ce169290ec3750789486e11581cb04bd486634184d2910f1dfc443864c900b228c4024801917e200290bc169005948561158260916322cc45852139056484645f87d6917b23143efc8850fbd1f4e45f88bc8f67118c24b40e9845203a423682468f2b1e543e942458f9a22cc3d9419984520664122520f84520912906c6c5088e180a905c52f0ab9) (ReplayFast.packedGroup 6 0x453c1a0859f077e13921ced11f10623adc4489147019244fc11083b309ea1ae432881f300da3e8c038910f00de414402c839d26a60efc8a7439d8676048c34c8295056e1fb445287ad07392ace12681029123447c448912e91431aec371489183e620c475b8071059a443a418d14710621a849a14831906244fa41bc4f50d711efe45688908dcb45343a9912e89cb139415b45658a56180a2b0c5610be615920f9d13f0dca07ca3d4c8ab0f511eee452889c8dcb129c06484f5228e367488f8ab304420ecc41080a11fea00540248043226e3d2c36786890d421a6c34e910f2296453c14a833d0f7601ac82890a502be08cc3df82b70fe620a445087670dc91fbe189866d0a764d9a3dfc3b5083610740f08463022209043978b1e8f770a540348167077e167c15b87ef113e1efc9bc81c08d9f032427a91470d724c243348675229a4524189853b0f7620dc43e88950ec61b3a559d11f228e3adc55986a1059e443a559c8311d6d20ee10c936a9063032427d9137228e13d49a34821843a201e02280a08dd319e441041f383e61ba23ddc679226e19a43dd803f09851fae0218f4a873b4cc4081400b801606fa1b8c115014507ce1ce905106e2451c3508299225e032427a93391d6e4dbc35c82bf05824c2489b8675090e45348a48807014201140218ff5075e3d2c3dd838f0a7607cc56087eb157d201e8a690511f46447c8978d9d043a429412d8ff5075e0934246838f014a2dea1b8c371073b0e74403914e9043165499348078e9a44ba1eec8bf104210b21ced1470d420a641f082c086e3451c350912f019213d41b8914f2612201a1b8d11f228e1a8414c912f019213d41b8936f0d720afc1609309226e19d41a483dd229a45241ce804500863fd41d78f4b06621eec1c7853b06262efc5e087eb8c42154a1ced1470cea45248a68653223e44bc06484f51b3a027c0508157020e08747a58331005a3fd41d7831302e61eec1c7857f17810dc689782e51d6d0326064837100e63adc03f934286e303248a3913f06e20e74038910f00da01bc02c911f1f4642940999051049a0cec34c8221052a3674291883b03de3fd43f582b7076a0efc8a7869d0d72194439e47eb894e1fac3f987ed115a20a44528831108a1eb427180fd0b3a000c99685d290772a6c41d8ab2873b451c1ce80c89b3f11a41d847e58dfe1cea1cec39d221e4d0475b47bb8cf219dc9ac9136873b3adc1b8805900f601dc3dd807b20a24c541b8932900ee3e8c03d90510d4244fc02c801f26be129c6cf8d9d011e1e84414884526224d5c8a7914b07ae106c20e82bd08c6120c1a5844d073a0df47fa87410b3a1f923ddd13f20a23adc3dd8fa29077122c12d47e5806620ec04747bb83da4ca4852812d011e20ec2ce859f229e0f5c39f437186e201c43744371a27e3adc3dd912f06e201ec99a4371a25e0b4c887912f20a207e499484a700b2004400e80771f464294096824d011e1e743cf8371115a229441887e5265a069c118849105194cb69aa932ca67f0e3c2c4818686e3129c02c879d0f4222b44148831108a4c448a783710a3a44dc99f858709824c6632484e090771e84414884509bf129c26f43718d424c241b847bb8f7601ec887912f05a63ada3ddceb7107601648978eb720a20b4c88780771f461a840f6801f2652023c3cd88ab0f521eec852824d26c201dc7d18059076a4c640df5361857a0ce4081533f9fea4cfc8a686710b12130299fc677249d20ee897883b266b0b4c887483b80ee4d82064d14710763adc06485230246027c0218f4b214a04fc88f40c9a28e4cfc06448438532492a107c20f01411fc6022809a86e33fd4897914d075e0e3c55e40c9a27e20ec75b914706e24ddc291937b20a207b4997910f0146447c05080431e9601147fa8049226e00bc00a869900d6129c6ce90a504664e04271883d108622b443e87a50fe2057c99a83b52602106c20e811108c609040648b14a66b1a640358295056e032619e835f22964cd406453818b3a17542e981e326ff186c9bec6390c8d4dee29181ed014201147fa937983de42929bbd14710763adc1b8852326ee088405080451fea3d2c6ce90a504662a4412186230c3e175a269c4ad09a54dde02193758442028299ac53b0de245221b8c3710cd2148c99a537382024c1c41f5335a25e1ae434e9334a657188c12148078e9245321b8c3710dd3443c9ba912e86e344fc9b98f4b225e148c1b844bf8cce0c0c374835a86e34dbc89b803d0d420a6415f8339094e1ae433a91490a7612fc41b887d100e447c189932b06e14dce8979373221e4dd6166911ea67b20c4456806b26794dce29186a105320afc1608487008644bc6ce80a1013e1ae40ab8677223e42947d1914d091a4dcc82883e10e92453a9b9c1b1049a096c5c49233080e2df29b8c48107c610c424b536f8d424db62909346a63b22ac3dd483ba63a20ea9aec4ad009e4d729aac5950b2e4d5489b536b8b6a0f640f253698a56158a9b3c6bb0d994d961d281a8a6071a7c257851726054d8e32d865d00594d867d1935f825a42929aec54709a14d6e2a285410c054d662c4914ca4e312bc34e851724e14d5e34a84e0a6734ce489753558ce245329a9c3b50e794d4630e854f269f17cc323483b9076451a9a6c8ad111219329a5c29905814d2634f8513268f)) (q (ReplayFast.packedGroup 6 0x4c8498180a7052a01949bd912b094a140c01e8ff72672059c07f8785a60e1e12895d13905aa44aa9bdd0530a0641329bcc03d0d1e4b1c99184e2a6ef215c41952259e8a1d3c7a74b79a0a6412c3a79056801f01240078b791e32087411093171f023e2c7ce8fa7075e08cc1c78b23244a090c31284ce96f3003c024888b16f219e4269821d04424c5c2e49225001a492c99b937696f3003c4458b790092087411093171e96090c99b93790b9218dc39484cea6f30034925937782be0ebc5278a1314d6289c996826b1fb60e3c8554fcf9e4e3f3c81d536d8c7209729b5cf49214608cc7f94fcf84663f3a9b0d337144d4d7e33f889c8b33166490c4b79801e0124445807307d621f498a84f30c9e134429585630c7e08741109317075e0fa49a08b85173a2e645bc873522654d76039887aa6af1a6c2b0400fa6ae01cc00793598ac21a6c9b65357801e21ec024867909a6134431085610de22272007c88b001a4d5c03980712622003c93a53578092057c04f53559f4a088498b8f9d0eaa3e9a9a9c52d0165366e6cc8d9b0c054d0e82984fd209d003e1109313043a07b499884a709fa019c8298f4d22223fdc1db8167049a029c01c8295037e4bf40074b7987fa2de29a0d32d26824cba5bcc40716f14d0616a9339a0a6093485353378c7e097299acfa91f4a1d3c7ce5331a2824c4c98b875522854cbe823824d21354cb6825824d213d4cae29b9298a6334c6494c5329a21a44b4166911c9f433e8427b8f9ea64f450488682d12239492e9258f8b02563cb2445d30f002a01bc10b888aa5774aec8a0850322694c867a685031e8d4c5635284f2a62744c427e912ca6233e9427e8fa0a60b3e942818f9ea6074444281910aa5e71a3c45f84e0a5a7085405052c78a6e4a0a95dc4fd09ee44e295bc5f10bf2157a93ad0a709fa428a065c0cb0059498e31c9214a4ab187c121524b826a050478c52358ac248c635386ed057d483689788bf907e215c2ba48b3915a0b541739106915b4484166911091571a9c15f48a98ba61754452c61b03d1228e31b8728913f0ed40f2488d871e454a445c1e303ce1224442c63f242921f635684f290f71a7c27942c384560b0a43cc7612419218e25393108473089411c424f844e093a12ac22704a920b631292308ecb1d6c3b242a385260a8a11dc225047508f6112823c846b089411a4237844a08da25dc4a5097512f625284bc898712942614257844e095a129c22704a509461138250856f0a5415b44e3894e138a3b4c75d0ed1207e416881e8fc320b43f047d5905a1f52413c885104d20a644288628f9322143e4478d90521e323d0c8290f411e2643e878890a3228c4284849914621223fbc8a30fed1ed645187b4901b22a440647f591521fd2412c8b310491e1e4598786909b22cc4264873917e21ca40ac8bf10291f9e44f87e690af229442b47a5915a1e923bec8ab0ef91936446864c90ef222c32645e590f6179243ac8770bc921ce43985e4904f21e42f2482590ea1792216c8250859208e413842c8f0f208c216400f8f0e003a3c2c785001d1df63be800e8f131e24007478d8f1a003a912c2292655453e0339356a29b01f4982514b84420eca1f5c4af07d5452614b92f2a28f0a6495b513f8ebe4b4a89bc4b3257544be03592c68f0712b43c1511f890648d22a1c4ad0a85443e256927482e708b40b947078ebe1c1a182c29b06090afe14c82be857b0a6415e424184520902121c22904850926114824885670a5c15942b1852e0ac2156c29705590abe14b82ae85770a6415d44cf895a133a26ac4ad09a91b163b086c489e712bc2794385853a0e122c2c4b30b090aae14b82aa84bb08ac12e42638456098a12dc22b04b5134625684d0899b12b426643e180f60f82272c6a909c9429603d932ea0a301fc92a48af895a22ba7fac1c300590cde082802c86630cc421983369f4717ac2b1432b86561132372c1a5004603aa0e0c519095e16c41f5400da23e00340e082d1221d0706372800d038244bc58f93209e97179c2f5855e9d6f19fc9ae4d9d890e4892160c07105324adc353834b06a20b0258fc07103e51fce41487f2958314b42a742c185822afe1e5844c8f5b20fc45287ad01fd2276295854e9137012428f930e91231af49054889907e4c1c08143e185320f8493142c385320b0c12d486b87764c4a42ec5f90b71212e14c83d70d560af2418c52b0ab907ce14c81f2900f22cc42e44c1894a1302372c6e5223d1fe634784e08f7b0a643de47ed8b421fae2f2886b115221da3dec3d524951b9675b82e900191b3e231849c83e71aac99b41c18eae0032064c4c50ba1003688f80c909ea07040068eb703e601cc8a385b71fea4d2489b84a50d3e088436787eb014116de10d8806801b4d04006455980fa4c0a287c5590c051396257807d0b6e13ca006c1f30192443c0e084d7001a0fbc17887f9105a212c287400d819202340f9807f228e1a7c0e0927320a2017427a9309229a0a6416083d7229e1bf41da82bf067212bc279859d26921ae489b86ed0cd219d4252914b22921a4c35d86e31136227445688a511121ef4006439d89ea4c220e0c1c1228e19dc37241c183e6451c34f883701910036326800d038107ce0f98059227e129c8a388311d6e01bc038806d20a2443c7d182950d320e7434d869d2296) (ReplayFast.packedGroup 6 0x19ec78cd34b057e0ac46ce82ae95671a1c1584a2388760cca49fc687055d22ae03782150135214e3ab92028fcf18ec9b447af8c7e097a360c19708d618949074553902e0f122a6c54d0bd6154a19bc3530d4e498207fc169066e4baa007c3531155000e00780ff0006148c7d286c11f3a2c7c3a58fa88e630b042b046c18006003c29187571f49192620a849689bf0c8c3608f448983120424c43eb807a14dc14643e1863a1ffc411428d8ae62154429924d252e4c620fbc067229e0cfc9b941bf82d249b20b2c3790751040e35582be800b0d6c2208301005a05cc2f885f90ac5000e07f800f001a24fc00280030a46019c27a8b1f215a1a5c270883d249a429c3a390ab0a3e0884850866b07d64bcc32085d10b0e165c260803f1fb5000e0078523001a03fc0028b1f127e019c038800f09ea147c1108f270d4e451c9a5833907aa000c27084df0d1e1cc48aa4003826a019c41e883f249a4c1c559810120a6413400192f30cd63c642604005801e0014291909f0eae429a002c00f0a46003409a893f00ce03fc038800f09ea147c7c0913122724484246874d22aa1aac1f082bf2696414c99c8339076a07dc08187ab0f5e4c1c92692fd0fce20fc0df828d09c205940028167046219247fb84c1008a08745114f81801e24fc00684f51f013e2e321800c9f0304d4033864325e53d3e890875722313d362fb86010abd3d26991914e9e4f135c2b0493f81fe003c49f8f271e922c7c3a591449e931d5c8964f4581560c12793c519001d2ace0318ab2927f14642919140913f22b429b8b7c81ff03fc7cc800f1f36148c1688fa481ff3d140068f27001e0fac44f80ff0a46444207fc06709ea1a3c270883d107e493498388570aea190428f910b0cd617442c384c1000600fc07f8fed049624fc997489f801e148c44f4b998de2449244fc00f09ea3d14006912f108a1fcc41f93070d320fac0338f2717320cec081889f05a24ce25ccc00f09ea3d1400683eb213a44bc41f88571731227e44f81029e8f19b4053803d0626031c921929880cb0cec09b8065014e14dc08087a910a615ca7a2c00f0a46003c28c9326910b1214442489f8496227c15b4f278442003c29180389e4318945cb4f198b0e19042e84c978a6a4a0a5ccc6430ae92e169418b7da6ee15ca511c587034d24fe03792ea916718742a44193832605ca456c03d258d222e33884c091130124348c67909a1003e00788a887d704d409b909c851f1a4434c914084871a7435c41b980e60282007c243043a08840078f811f163e747cd848d03720a3c7d286a126120ebc7d3838f014a309a147cf9d05ce3e6a0dccf9d1f360b347cc400f844208741f58243001e010c44581b9115a048c048828f1446019c459893f22124cb44449118927f2df4126893f265d2df62b093370d364c241d78b7d07e210045c2937117110a3e8278ff3214644b412693290d420a3c98483af22860e3c5be48ad8442003442088ad1732427c49f909a915b088445941b9915a06e25ccc135049a4d825cbc467241d2de6242825a94471a8415f86ed0ac12226897833b111124fe166909c9167412c82382cd209122b60389234911b411c82982d1209121ae244825a87d7090c445807307d621ec43e8221266e4cd41f49341170a22cc8259133077e4422056c0ad01d9173e021809e84870034121821d044221ac95d85610d364adc7a593090b3607a42e7486b80e621ec43e8fa10a0622b48984243801a090c4359359262121ae039887b26a92106038809e85871a743f24243843a090a147c0710d420b0a121c28f04864d62147c2431116003493a9343026a0934006822126264c5c1d7888b266e0a3c0488a23266213f44468ff6851f003c021828f099e1ca431b85ce851f158411084ad001e010c2e4828f09a2193c37682bf00710a3e2b0888b266e4adc0069275001e010c14780cf00720a64353934b005a1eb61bf8172851f190c516424380e621ec43e81b9844200e6459913122120b4488c400f83da222c006800f043a0884925828f037200e478c8f9f1f023e2c29b82331e96090c9328b448073222c007821d0442003492581ed051e06e401c800d043a492c49f8f2d049a4cdc0af8a2680730034445800f043a07b4110828f249606e401c87ad0a6e003410e8039249624fc2b08f4b256e4cdc34d9265172e09349848fdb0b3642ac3c2c589192d00e6925893f00c63d1c7f890a1226a029c0b38039049a129c99b87848f5b0034445800f043a492c0f68221051e06e449f80630f5a2de47a68f491e423cb47a2868f02ce0934270886b05aa20fc4208f4f1e824c1c97e8071020606fc19c83b525bd2de6006800f2496222c0f6821d04420a3c0dc893f0f5a14dc006924b1e9649940af8a688f5b018c7a39139214244d4053868f049a1eb4270493f9e4e413c8268fcf014e00f429b8067018a1e8c3d3929710664c620dcc07307d621ec43e933703723e747d282d51f3106e61f48b7900c63e849a08b99170a06e449f92251e9924fe25280a7007a1e1607f893f0f093e86895910a851f492c147930526ba3e82147d3032642018c9b584f71e8e3fc485080a7007208cc12680ff0f561ebc3d287e7018a15a4147536b80c644d47a490a326d600f429b80a7049a03143d187a901fd4c8682784f720994c0e039887b10fa))) (q (q (ReplayFast.packedGroup 6 0x2d32963c61f2351480e5a5846d258e2b4413b8adc9697480c59b827716954b1e9638c7919531ddc65452c7a40609dc59b80dd043e0902513c0dd04820ccc1968195264d1e569909303144e1194656932b19564b1c30c80a507de105420b8c6318720dd424e843b0f2a1724651532b88ca09ac5a780dd0482065c0ca8465093a10ec1999329865a4c9e34082b0a6434c0c990923715362d3a991c46509394c86655827514dd4c762329242a6074c0c3b5877119514c6615a83c2a6272d2c06e8a6aa6231dac6545303a606289a982c76b14d94c0e2328649014a105c2e185c904321cfc39292fd8ed64bf262fc72f18bd4bf66308c37194a328439781bd0e324262971c07700592e2638887131865289e48a8adf0ed62b8248ccae115ba1db456f491583da09bc1328271256a2e2451389151696037448c4b158902127248cc1ed093a10ec971491583da4b1c24e9243087210ec24092e301b2033406e80a507de18cc23f8919122a2c5459881b325fa20743ef87c904ae03dc0b080830c6e07a47a582090bd217ac03981750ac600b498a85b302e54bf615a83ef0e5e0f22971c15f02c60cb403691e2a5bf1b640708332a5a70e943924a2795ee289c30f8c78a58f2d3c06e8834971309b41328a1304e229ac54dc61f03d1289e95a8af7235227fc5688b8904da29724ffca2704e609bc4ff4a2795360a1451352b588ca11b457bcaf7256a09ec1348a9aa56b2b441328b88a55318e490d520384d609a463c48b58916480a3cac45b0e3606141cb8811101a1e5445a823d0eca02d43638332a51f05ec11c5275876211041975273892e49b621d832e834306849074827904e2312925c85f0b15490e241849ca46b187c5cb438986ea0f7218ec3890639485e22b860f018648260c2823ca407044493151ff8d420af2101d157040547d642887d0a3c7011c050486f90de23128e4c685055946a606e8246a30308e48abc7cd0f85453e24084110f6544ce02882aaa12f19ec15648358c3e20d281bc61f048d1926240864882a302fc07d836104aa05447e5c7b50fb93df633d8f13808e0aba445c51b26b9208e03a921682d705ac1c2433780ee0cda2dbc8051045018e026816280b316244454035806a016400780632301003e03b800e80c7018c2db8f129c8b01341574e438d0e453a3dbc3c50b4b491c2d24035a352018c7898035059e4602398c051226506b602581ac8017093400546c38d0e015478c43cb80f649ca1d3c0510d0a0e9c158435190d216821a5c04f099d061e343805509a900d60318f131f9646a4361920323fe48d48e48035030e0b6c8ab41879c8a390c02c86a726960f2c15f8351069611348ff80631e263f2c8d4812f0cf63d147cf839f009a478c2a682ad1efa0574232853714ee29d43b78a5e806b48d48e490a5212e00d40318f13025e016c008807f23ea13fc16d91570e6219ec89982b1011e40dc1c383a30f3a1e7c0b392090f6e215c0c385730b0e162429984d523c548d603182e51e251b0e03182e91e250c163618304a44b05a41d081aaa40f16cc288887ca29f015426945ad8b5a16a430151458b2a1e0a7cfc0551e89166602985988aab19e47cf450f8aaa143a8a1c8570f3d00d60318f13005e00d40199157206e44ce33d912d87420ac2895c6732531427e339932a90a70de41f3477d8a3a1ae2149c69f0a264c2202cc0631e26016442992030526427c7be804d0ef94496350867b0d71427e4299203005e018c78991a9059e0b9416d813b230247248ab90a500aa014484b91e3206e01740f8808f0f3e215c8ff80631e2604ec84f51018d3e428e28b86b8a13f14dc2b942938526455c33d84f500c63c4c8d482cf23023e8635086b88527018c1498f128e63018c7898e451c8619ec1588fa1212e1cc403d8f449f43018c78981f903e247241d090369f3f144c268485380c6214c7894f818d5a0afa429c2e923511e8e34a8061006204f403284e080b3018c78980590efb455c149c2db235101660318f130526472402c8731a30216de16791a88527018c78982e52351016690391a923fe018c7898e451c86052417492030cf63d1485282b100b201fc03b9097074247d47e5903709fe00cc0f8914f00cb4aa404740639c8a390c8d4885323920884031804300ca1464291920305ba0b448ab918100e2026c0ab8731051b0e7c7c0406580c6010c42991c9044246a4050807300e201b48c082c505a2455c901867b26ae1ae2031d1ff10a6472411080630092147c95a4063a3523df40a18f9f212e478c252803d0a6e0a347d08fcb014e018c149807300e247d48c084f700c90a4e7cf90971efa214c8e48221235216dc0509037008e059c8ab8293061e1df43d180c69f43214c8e482211f3e425c03685b70142440481b804703de3e848ab428d89ea14648fa806905193e7e7be91a91136478c7cf84f50a4647fc90190538286227a7cfd1a9261e011c7cf9156a09b085c947485390a646a47228e4305b20b348ab8fa52301412e34282b09fe70de424383e69fe319ec28d8fcf8d3e1ae27d4c1c702e53e9e03792d29f4b011c0388f44913b19ec15747a98af64b8a07ec6211139002e03187a9263a002c07e4fa1a3c60a7c8d48f7d06621534187853715513e7e16e82c505b2480c8c090a523913e762ad86f49f030c941554f458d42) (ReplayFast.packedGroup 6 0x371471d93a58d420afa9cdc5ef0c0208bc11692690aa2256c023802f086a111c199939b19a20b3c68782bf0d420ba4691539b86264e6c29d866d0fde2edc44a833d0fd24a649d18cdd0a0a36e29d1c2bf0d421bd29cdcce9059e36cc15f86a105d2381a9ccc5091c054e5e9cc93971a4d4e6618783131b45256e21a8447066618042f793991bbe34449cd854f1b1a0c544ad85391bad4e6e21a844706662576116822f12b94e669cd8435088e0ccc9cc86010bde153c9d18d0f058a0b44686889d1a454e8e116822f0626256c9d0853924d236e4162800c8eff13d43bf495d855e0a5c329802c92b708b4117895b12ba00b29d0d3a10a7214d468b53a19a3e14ec701539fa73e0b1416d8cdca73f362c1678cd8a73b4e7416e82d11b154e766d082c51b794e6e21a844706664e64116822f1b824e6c0168297058a368a9cdc435088e0ccc69386010bde12b42a88e0b273a4e6c6d1539d8ca60aba9ccc601045a17bc1178299005a12b432985512732349c9ce82af1b454e762568e0b27370c3c4ae85371c554e662f78601095a15449cc85ef0c0212b42a8831112ba4e6c68b85351a3d4e6e256939aa733194c2569399062625749cdc53b0a72380a9ccc2af1a194e5e1888d0c84a306d412846c38d5a01fc3614c9f8516327a9cac3a305594e16061823a8da31b4436a8666a6d70a6c14c8354a687183494753418b7215ec2eb530386020d6a97ec36b010e0552950c4890c7a077412f52378cb2193c39351d58c1a0a046c751518912072c12d425d8c7a073412e506b8c7a073412f50558912076c12d485d8c7621742b34d8f88ba02ec11d4ca9942209ac5124c9f850209d457a4c5da3aa3c1427d91e6986b13dc2828ee295bb043c27785608833184438d8765254248a21c4c3890f2a106456e8277195130862198bf098173aec8a882d722250d7603c85b886b30d7421d835897eb11ac9b54bf1822a1bb41ad441987121e5420c826915a12f461af82f506352f1630f864688330e2454d8418977b03dc12b4b378cf60aca527c72d244d1fee30f921e8f6f1dcc6564419a6062cda1c4c79508324d0c988838908ce118c05284150ff6293c1f785c90b8608643db826725f9293e5918267149d1fee1f785c90b86087c11082190e4a05840b180f725f22ef43fd8c33186e30d46108711037a415474982db20d51fee2e185c905422cc43fd87b696631c4c38c8ca08ff741547fc818518ba06f464f4389a6862bdc9c984190f2a4d0c988923724861924052849d07de087c110821908de17242e1816102c603dc05a92f9177a1fec1c48b308ff72fc45fa87fb18152ef65e28bbd17a21fee1ba934087130bd439f822706be0e2461c8c3518421cb40de906c871311741508d8f1fde0c5c0c287fb0712317291bd393246e1e543b5938496632c8c3dbc7b7166148de91b8b4ea7272a6c98852fd8e4a1cfc97e8a6ea72310540525311a6224e3e3b8877519594e3635582bca71706249c4c58302e54e1e2778728a70b29b41338b4ca707119c32448bd8c6611fc39a88bca70301dc15d537b908615829b9c80d07290e6622b82a1080e0e629b5c19704814d8634082aea6bb117490b871b0faa22ec64c430986120e4a9acc3d500f6497a9a1c79526864d645a7826515c14d663ca934326aa09943b58b4ca6ab1dac56f48bd837a1da445e8256a6871e5454d934326234c44655534384e21dc4570431987ba1fec18c532180f60aea989c68105594bb615a8342a47f48fc1ca47958f2a2e6a45ccc99117208f2963c7130731480e1ba83f507293d5606f924499331b2430a876498f314ac2a44c7788560c241ca4c758dda04542b14c278c6a191a4ffc53113fd2d2e15c92ec96931b5c3698666883310645cd84190f292bde20b80a48f2b1dac5ce44198f2a10645684adda68631e2568d35518f5297606c80cd005927fe08480b2922b0de41d645f38be6153a20cc26908324c0a3dbc3750f6d229e33f84d2883309cc48a8419114e4ad496347978f2e2192453c0e908da09cc13b826926262b7464c824124ba1e0c248849310cf46147aa8537230d106620c8277195210643ca886715ee4ad44ff4867883209cc134920310ce0dd4981846d256a187c9078197149d219e20c826924060fbc43392b50f6f11dc2e185c916922d1c31881bd0e6615e43db4867a64210623acc0e102c510663ca891515a210643ac8b4b14ba49745c48c7a8eb31e5420c891515a2172463a871118f510663ca891515a2480c20c8c2714ba11dc1f785c3043208849ac8c7710e2219c0de8733103e229c3ac83c905a20b5c7444a5d88d22d2c63c819704ea090406e8a5ca6b3170c2e48c7718ea4d5e31881bd0e66489a20cc79524060ed41c38418a6ab1dac63e53438eea31ea9a0c4770c624d02965c09125954d060de873304ae0f14998c8190fb54cbe35382bca657187c90752038f2a4cac9018a5d04ea31e41338b37122a2b44236861f043e483a995d203264309cc963c77714d94ad623692c6a4071e5448a9203265611a423692b526422cdc63d932f184d4c862369320a6571e5448a9203258e2bdc9958c4d08264cc461353398afe05ca99ac2c922c14cc69638b3718f64cbe389861908b2170c2e4822118ee31d40b181850af202d42c7823d265b1f54432532ba58e4c8613493038eee)) (q (ReplayFast.packedGroup 6 0x19d415686b887cb1d9c64e42ad8c0217dc34d869f0ab9068e02b80c50a46373c33a822b1bae44046e984f703450aa632b86da818b015c33a8055009236340628ce0852708b421e84430456078c0f5821907c9068e1c48d72818b0b240628da880af256c14980571b9e01540248d8d19c20b8c1648ddb1b5219e4062c51d1f41015e1498d111bbe256c21a8447066618042f784b50cda14ec2a88057062a36340288d41008e338425a802f045217bc2fe81a30f1e4a6441988390f4e1e8415686851bca166c2c48c3b16a202ec0bd80c48347011c67082a90346141c27d8ddb2202374a0d1c0511a82011c670802f253220cc41c87a70f42068c062839d827235ca062c08f00120a8c06241a380a235040238ce103f635ca02bc5ef0c0212d42a882931a22377c29d866d12b600bc21a84470666015c023805119c235040d184bf1b9607fc17582d31bb636a4350839d179e4a6441c87a10a2e374c6eb8061027a023a25fc1a30d0a4e520d1cd41096a17bc2fe8de50b3621e202bc5ef0c0212d42a882931a22377c29d895b086a111c1998d8d097e338402b88950ce6068c1d28bd70dc6379244acce11b1a0b7c6e5478f8a0a375a339c21f0a7608ac5b58229155206a404682c9179e36a49ac8d5f036a16f45ec44bf84522c1c0228d41054708cc6b9429392b610d422383330c0217bc1498d270f1e154470584bf19f2011c9cb82a30ce6025c715888f828614dc51c46739c3a38ac29b84f7179d19be51b8b05017a2f3a151c293086a111c199895b0f1e382c25f8cf9008e368c33980451aa64e5c2f786010aa2349c3378e2b0a6e0a8a337c29312b612fc67c80471b46111c21e82c505b20b746e08dfb1c6e1a8415f851b06b608841b844bf852610d4223833312b6005c00c84bf05d238da25fc2db1b4619ec3008447087a0b3c1728dc11bf61a8415f866f0cce1b1400784be8f1f01540248da30d9b0b6c67c4693814e04a40634293886a111c199895b05261a4c36683130c0217bc3c7854f19e214e40a188968f1f1b341898229009201143c78dc51a8a35dc09f82331412025454582c505b20b740f78db31bda381c8528d608f1f17bc30080490aa2011402383130cda14ec1518d3b058a48c469e42a384522c1c11980470546025c2918a39273a04a40a1800f1a650a8e4478bcf008e08a4583802f273a003c44a8aa902f605f426188390f1e1acc1518da0912b025493f8a38911f01240238045111e1a6c984488f84522c1c21a85ef088617f41d8859b177e06145eb46cd99a201240238045272e343416e8d230d361b3429193088d9b341c6868d17086a17bc22185fd1a560ec42cd86cc906f2df494c46938d260a4c44a82e91a461a6c691895b002e006421a8447066610f416782db05ca343c686888f057e19ec41b4895859e003c68746938c0217bc2a7869302760c4c0418435088e0ccc44a889782c628e244ac53905d2389a349c2db0d251b8e3888bdc8d271a4c041939f0626256c21a84470666180411685ef0bfa08bc93480510cf6154417286e3272a166c1678db31a7a371c29d88798b122f5a371c2cf1b5d1a4e17282930d3604ec189895b002e006421a8447066610f400782bf0dc619ec34988378cbe12fa3d1c53b1e8d1b8e0078083086a111c19986010bde153c0ae800d0a7228e2349c00f0d360064116822f24d219ec3c5866f1a6237b429d88371e8d19be22185fd03e61b8a149c95b002e006421a8447066618042fb843d0bde110c2fe88790cde0d5c34982db05d20b9444782931b4a38ec3d18dfc911f110c2fe8d0d1a4634543d1c67b0d4207cc3d142938bde18044ad85f70bfa21e4223843d0cde0d5c34982db05d20b94149855106b610d4199813b27420c4c08a8a388fd322543f492988f47199c371d3950e0d0a4e00b8019088617f402a80531a1a36846c98d3b0d4219e40f98bb70cce1c1c984829309ea36643d1800c8d27111c21e866f06ae17bc2fb86010bfa21e44ad80170032110c34986e3096a371416e82d919ea3394350867903e6199c38382930ab91b8e3498cd1062610d42238333087a19bc1ad86010bde1544674853b022a4e6c51c4693888e10f4337835b022a256c0248435088e0ccc67e86931b8a0b7416c8e07229637b2349c447087a19bc4ad8047272e17bc30080490aa201141ab8339005e10d419986931a1a14ec51c814300191a4e16c93a10d251b362c4839117811a4e33686bb04522c1c366888f112a225c44c87e90f1e1b8c26182a30d121a4c0c2934b1a860f5c6ab4cfd8c0208a42f78d2919fa0c4c02480450aa2383c6aa853b1b094e6e668814319e137166e28055009233626e2cce9008e365a6c5c1490276347a6aec3d526012ede116822b03da07fc0f88d931aba0f540f0466fa73619bc5db8cd9273e0ba415f86a11b412ede337939b273e0b6c16e82bf0d4233d2337d39b0cde343416e82c51a464e94687466f8bde18044ad80490aa210d42238333273637149cb80490cde365c29d8bb7067a4e8c6c5466f80920b74162866f0a76381c9d28db28cdf0b1433780450d7600bc1148bb7160e1b341b2889714721e3c04a93a305462aa40bd8d3c9b8b369416e82c51b894e6e4ad8435088e0ccc300822d045217bc117926900a215449cd8e0f1a52355429d83131b0b2c1c1198d849b8b) (ReplayFast.packedGroup 6 0x15c693822f009a180411689c9052e00b425792c49393272430085f70abe377c0368cf912ba0b3c6e04a09859e33e24e4c07319f228244aec6010bee4a1c02b8d27009a0a5c300822d0bee08bc01684af0abe015c693822f009a18041168297005a12bc2fb800f0ab9015e05a80571a7228dc4ae89c919f128de6e08077005d257602b8d39016a257202bca3719f203dc30080b50bee157c0398056946f03dc30080b50bee2824942802e942701ec1ea82ba941337044e4c2cf1bbd26de319825492bb01b402b48d7919e298c3b98a84919f1dc43bd8a669197376c2808dd2911f01fc7c047a789fa4bca25fc22d04524c921f5c3eb1b520ba46de43eb859e0b5c6ed4139805e0044223843519c204e4669807707d612fc199889d273d12fe1f5802f0272334c03c87a687d700bc09c8cd300ee337467082d119e904e601783eb19da01f466a8ce100fe337419d843d01ee111c1aa813887d703dc1f5413981ee049c115815919ae09345104127897e00bc4478d110272049c670806d1a5d223e0a2813f026633440368d04897f00bc6b98d09025204ec696806d19ad0ab6114822b1196233c13488d6816f194c32a802c805f0ab4918802e80cb00b4257855e805f26dc05b82ad05320194116822f005e389c3b384af005a011c16e800c805f02dc15682990c0208b42fb822f005e011c25f402f80ca02dc15689b7005e18042f782991366152c2238435087a0cb43b38f8106b628244ae8115111d257670382dd1b2d12fe016839d895e1572017c307018e00bc4e440c7808e2572017c299136612fc01785031a460c3c6d0402f853226cc25f822d045e031c1ce84af005a00bc5048143061e14dc5c28da09413343416e8d22936f180405b82ad00ae17dc33a86a1136e15724e4cd1f061e003225fc4bf1a2d002629b8008883305fc20c48799ada0b646ba439d8c0217dc2f785fd1a360c3c6cd42ad873a01949ce887900ae019405b839d273a0ab433a8767136f146c35c49b3845a08bc25680490059267637885628f1f29a450980c3146d12fe1878d9687d7180426b92c4873b0e74117822d24d218042f7854b052e02dc023802d07d6019402b84bf1a1e08bc1168297008e00b425786010bee157416886f11a4512fe117822d052e011c01684bf24d21a043c78db305a2381c4adc5230d711e3e0a18229045614dc27b88d9123a250c4db809911ea09946b782d10a4635fa1f5c4af016e10d4114843d0456346c6ff8537123a250c6bd823304ca09a46a488f5133a086c24b439d9b72347c05b8065045a08a42f785fd045e0b4416282cd1c4e00346f9829724d2011c398849f005a380c6a58e310b36162449182331af9031e26b8766801313dc01e857307d6215400487a5018d02de0328057073a1e3c05b87a78c0217dc378855c816f180411682290bde08bc1158d2319ea389c70c80311b1613fc253806112b627241878da1052e49a42a585251c0e2d144d989b7016e00b40288d4f14121e7404782cf05ca07b40f88dbd0f4e37da504d24d0f0205e425e49c99a4633d47138e191b16256c03084ff0062180411682290bde08bc16d8da1052e49a42a585251c0e2d145e789b7005a01441528d4f186205ec0c2808f255e12f24adc22d045e14dc4e48e068f1f0e74032822d045e256c67a878f139349a444ac2db1b411e3e032839d12b6389c67a8d8b1a4608bc11684af0f1e0a64016802f1c0e141429b82db1b4201446a789c9112a35a24e4c7bd1071225602e81f11129256e02b88978cea440244ac5732286023a431c2db00191e3e4318601088e17dc21e822f045621e41ab878f0ac521e6378805690c70e740328cf5059e36f241cc2e51bed1e9e6ae8d68873b0e74116822f0f4e49a441c8507273120e6678850319d11e9e03282e905451e3e0b18120873b0194174839c8cbf197c36d439d80ca0e746748cd120a633c23b3c6010bee15720fbc0a7025207da1cec065045a08bc93482a385ba3362062c22d045201440d34065818a376c688822b05461d9c6e9868f00ca338402480471b9e363427c82e10596372c6d48dd704422c7c4568d5d1bd220bc6af929700d2167c2714065805e0b8c175850105ae01846c68dcb1b5201440f98d411bd20e740f682191ae6357c09c806510c50e76030802f04560e746ae8d5f10c607c40324767854600bc0628ddb1a221e3c67082e30ece36340288d408f1f0a8c0628ddb088e10f402385191b1a0b841658dcb1b52088435680a317e20afa3b3c22d045e0b8c17582d71b1a372c6d492690f7a017c6e78d5f0a0e07c46eb88ad027a4d12371c22d045616cc0f1405f80c2017c02e8dd31b521ef46af467385d60b8c6e5912d1b190a8e0628ddb045a08bc151802d052e0a6432bcd8d059636a2151cdd7018a376c6888601045217bc11584ad1b9e152c29b891d128622b441988570a6e140c6b9814104d615da062cd110c0208b42f7822f018a0a8c01684ad095e373c6e98dd70a9614dc27b89b70a46338409e816311b10a8e06280570cea344430085f70bde375c1518dcf0a9614dc3788de313921d9c6f492710ab90a8e14b8d8d086a08a422186e90a3a350426985931bca0ec41c882a3121d12fe116822f26c5068e65d876b197103160d18ce1018a373c6888dd7027a141425f85171ba601841f544bf80ae)))) (q (q (q (ReplayFast.packedGroup 6 0x15726ccc4410659365e0a48f909b27010c04e4d8b8d5601dc15f4d7f80da35fc04d4d8580da027c6bfc013024135f62b382450299080e2308203244135ee0e58d7b0c0134ee31f825f1a7648526bdc3e70d560afc03b825a9adf01bc0f34d619a6e32446b0841708222bbc0438d7b090635ba6bdcd371ae632426bac043065935ce234849c9adf306c698836519a135b639587689ad301c49a54d619a6e02946484d5f803603b26abc3a1065929a636b8a689aab1f7407d88050685354e3b98cce9a9f06cc1e24d45a65e35126a5c63324f53526425932f20a20aec9c0885d80f621726a2d051270215826a1c777183535060db8735047d2efe5778c1b175e2efc6374d319a6231ba69ec441076134de3b98d369a77070c08e45df8db20cc2127d21101f6093c2ef82549a7303c47984d378eee333a699c6d9065d34c615a8c1a9a5f086412f4d2d89ce158208fc63f0dda047c9b44d2b853a34322f9c5e70be5093e11392111002093c1ee4cdd8c663372694c1c91fe91f5e036809e8f271f5c3b243d38f261f7208ec11d07a5349e23d82549a2308b41bd92228237046c6884bcf81f611ec5e74d238ffe1f4268fc2a525ad0cd623486d7054e0cd268dc7210759345e0c7819d005931de3108c76898b13142a64d1588e211cc5bb4d11822e00b2687c37d0e0d1b1629786c49a1b0dec01643bd8342321a127c343077a093a684c35719fa0d6a064c0c90a49341e026889c9a0b01dc0f94cfd80ee4d2a67ccc0306ca3e3c67acc0318aa4e04674c2b506ca42ba672d27f1e6243140958f8e99c304f47984cdd81f6095266cc6510c9e1d021cec4b10739335e153833099ab484c24a4cd3809e1352668ce9b215e326603882ba98ef13142a44c3187361132124c62304912c1e3648b0697af1ddc6164bcf8c6209525dfc0fb176f06cc1274b85999e1ddc64941a188d606825b5c1bd0c62094a387c70f26992c1e05f831a960b1b9c3758666955311ac9074a6988d20a9c17d832e947302fc97e415188f605423d3c1370f4d28de22b8c76941b13f49bc479f8a561e7a149c26d05251b3603086cc8833116c20c4a0984fa4d0a128c63104a11e8e09487a293f71164947403b8076427a3d5c45d0f55267631b93688acf11842b34041808244aa371c07d0dc5016601f8058927f117c64c493d88da46a20d0c62303410a36026828c922701f4903490b890a498a450c695067e2282416c2291059232e233819885671a041594895895e2822444c055127d21f6290888890f301fc43e486b80aa452241cc48520d51eae30b93848f5322bc75b832c8493483c12380a924b5067e0cf82488f4b18440be846104710db6229836d09290f1e30b83c68f3f4d7c2a5476781ba2fd235ec1dd10d51a4e93c825282a709547e581528ce718c40da82528caf18fc325c113242918060e5848907c517f690a83888bef0d5c1ad80a925c5159e30c823a879301e497243c7817a08ea159c04d06520aca11fc3c9084e0f1a0d6c04b047e4cec0d645658d020c9c15744e5911618ec28d867925362224310857b0ac910f6310852b0f510fae73282c51cc50a8e7cd8fab0592399a149c26504e2286209cc07d09ca04e202fd24d00bd04e62d98292820301b451c40a780424b22032c06513f605f45064065830a05fc4fa405f8cd64a62018c057087a017c1f58065018e00bc03f843d00be0194063802f07d601dc018406580ca376c1718d8c80cb0ba444a403180be18042fb80310acd017e21e80650272338467a80c7054500c635e843d088617f41f586a70cae0f2c02f82e905b6386469b8d691b42129c030812f0d02031c0178d230042004401880a70f160ac415783a107460c1c6a7870703e2059c425833902021eac98387a50f0220fc3cf86930c961b3404785331c0e13d4457405f887a195c4658d5f1ba6376c02f82e30d1e36342708681018e211401781271a221e840088031011e19cc0f88d408caf195c17582e91b95195e41c8dda818f0134063443d8cea1bc48808766855b10f41568656887b339421e8cf4897f014c25f46579bee0b8c6c942ad85d60ab221ec2e105d63362156ccf505be3682032ca3700c9031e3408329055d01960178043018e180411685f7045e019401682990cae148c489406590f210f40328435092e18042fb84af121624f4156490b845208ac485493d9472157a489c09f1472267243cc9131ade01c40328d73005e031c43c491380ca35d41668d7280cb0884032490b922624f413f890a9227099c13989129473055c01740c78652031a4e4ca89139101960328011008600ba4e4d28b13e902de116822f016d019651b89c90142026c017815700ca148c32b40658c0208b42fb822f0532019251bc6010bee4a2232bd39d0cae376a4e4c6010bee1a041578329251200ba4aec447086a08a411780ed01e2013419746cd89f6138202bc6010bee1b342af80571a4e272402784ad12ba368c5048dc1058a377a504c22d045e0a6403f802c939325742f786010a921b3402b8d27139205842238435045208bc021832f01e527264ae80571a4e111c21a832f13911b366ef895d1b46015c6938447086a0cbc4e481570d99272630082290bde08bc07880eb009e15224aec0571a4e180411685ef045e01344ae8dc1139249a42a492d51bbe28dc0ab8a08946f) (ReplayFast.packedGroup 6 0x1c649ca53c5836a4f0e9458672a74711e49d1464b8c7e121432553c186ea4e7a9dfc27317014ef697c9133048135ce0da8d72a7571a14391537ba7564dec62353ab8e264eaa9ddc623048d4ee677587511dcd4eb68e290730b3e46e2938d3ad24e14ede071819504814ed69468e55027e3b5a9d9c21504bd4ec67d88d6ea75f011c04d53ad8046007409050cb88ee432a904c4590c2648225bbc2bb193201ec1114afd96ee09fc1398afc96ef2cfc1338b9096372ddc1338b1a833f188c23680e3033d1ebe24287aea3930b2c78246ef88f21bba66ec47d19b915468e4931325f221ac8998550a7571c4461f4d9381de364a71bc11d1c6e00b29d4c58302e6111430147018d521c029d3c579096e162a0aac56b02a94e8e6a587db10321cbc6a753a188ee11fc638539f85ea115c3c3539d88ce4b6a6a7c37507e6353a9cdc45b0ec90e5e4058396a7330fcc1cb539782de180a9cac45920a6488a9c2c3f307894dee38c8cc2a48349044fd537988b205ec88089faa6e70dd41ca4fa38bce3e8a6f9c72f1be54d8e011801501d94d7e01180ec8ddf18bc37753598db21bea829c18520a54d3602180eca68b0dfc1f35343890a4c8a99dc1b5040d10b69b9842ca66b18c466553318ee63122386c70d0e2e1932992c1850e320e5a983c69f0ccd125620184949c8b1b1c37946e59c8a1f3a200c70308010d3602586e4815f0d3405752f38866125a0c0c76b189105de0bb81810f190d5634092c485730ae41aa52e3865e4b5602692c98cf60ac2962c04705614abe33d8330a50b1bb437b527f8d4233f2911c4590c26061411c5213808a06925b5c47716d52ace02a8ab2a2031f3c4068392a19706f431883c52662094a200c01507090fde1fb8c25080231521fbc3f107ee30b2829d241072d3ec600a801d0135377e30c84611bbe159a7a3c333065e3c6e026904a9cc7013402583a89b9737046f98c709b831cbc3998cca9afb4ccc3d54d5582623a6a69bc6f1252903be00d801101dd3456319847f04a526de23f89b689d31ad427485248aa318842a885f90b352f2e2358bca980713d40204bcb832e2fec5fa41a3a40e118c92181a2977f118c9664b858dda4da25a5c67b0cee0eba55ad37b06b12a760ed8b4a91570a6c14c83568f634cc41e046ef8e6a1da21b6c1db03aa00b2182c24f00f60d52127c6ef06b5068e91181a30822481a0d1c1a308c6481a0d1c1a3240d02be05783048347093c5c292231cc6105c3d884851f6222ac2f38dcf242a03dc1b680bf153a18940d1436d85760db40918e4b1e5e372c6988d7d220122ae12388ab153b2a747a348ab86da048c72580a319321ebc79788ab00de34c400a804503ce3c7c2de876b255d1ec69118417170a398c3d88fb11cce02fc17a90cb1aaa49fc9228a9d8ed63c6a127c24f240d114e6e28043003603aa127c0b525b6093a1b6c0872255093e5c292231cc60fbc3d88c03153a34545e5845306da20ac9088ab5177e0bd41279212980734dc60147b1970a488c73184171cce3ec489582f5250a117c3d890529b5f36bc6e0812502623d5a957cb6515e205f4662528f8b06180a945c7db1c8b1f141034bfba51239141d44ab596ee307455a8d4b17f54a261d48685075922de16483428bc317842c5431b88be0c6c45b8764a50f02d492247b181f63e0412787b1010e0532942cf81175e333c66e80fb250935565d78bbf1a623552942c0871f9549fe3b58cbaa25744ac5774fcb9f96053293cc045034d348e691831aa4e301d40f0526985ea0c5a92dc06d013548c6972801125e1488e0529206a4431dcc64852138ede2ec25e5cbcb17d21dbc5f552079a6e2a728d4c5350081455e2429214a29318842a442058f9e1f141025143881e082a895c76b15e144063b58b64a19711d423e8c70a13f18fc90d424fa422093c66e8c70a0a71dac5d84ff59a460c5a7d8cbe90ed62faa7d5c2e122c1377e3ea8dde9b170de46f28d8b07cd3e0623d847d17613d1e5f480bb16c53c6e5b280bb17d53b167618ead05c23b2a733cddb183539963e880bb05ea1ffc18b4e6386ca0dac5dd4e3b8362081a718c7330d2715e431886929abf455c1064cf98c2638c267ad2e500224b5a674cdc50086357a601cc55180633d467c8ce901f60aec5c88e3783924cda70cce1922424cd476c4e199c320b5c17191069c6305f411c4e2b9d3a052486a46ef8dde4d2c1aa4e27839e2d2a70ec40b081e2b526e9c36f06ca300a1cdc4690736374a70cceaf05963b026fbc4d5030e013c1964d6188d20a946ba4acb87fa103c5654b859a6e2e146b084831bed383e23083c69c170b9417482cf22d9381e1668ec49ae735cc3ed4e03823a4cda6ffc461244137f627485609ac334dc6fb8b85090235146b08b85090237f46748dda9bfb1dac6384dfb8db21bda362cb490d8a199a6fbcc930ed635826f9c72d18d537b627c8efa9bcb0de41f14d738f8a082a5c2cd731ac21dac5c24de386ca0ad47604ddf91761d926edc76b1839374e190844c9b9f097c03a9214833b11a40ce80e30481372e04d8dc5008a09026e3d0af1f1e0d048654dc58086026a6e0ce671e3604f47d84dbd9b66339c1738cf69b53103c6d44db399c637341758ddc9b5f399c727812b1dad36a60438ed09b4b01bc0f04da3a5024b941994da1856a0ff48ad4d9b8c76)) (q (ReplayFast.packedGroup 6 0x37bc6b18233091a0edc59754199bb237d41668dbaa823011c27a84450bf60a5ca08802ca82f112421b82ab05621a041995411a61e20840b9540fa62e4a22723d415052e1a1c3df8e139b7e1d561678ddc89e31d54a0a84f11c121a1c27a82970bea12bc2f687610bfe112c3808e430b2638fc3a28e408eab13c427a87551c861d2c2fa84af052e17b43b085ff08961a1c380859317e71d4472347558ebe1d3ca088e148e9f1d3c3a38def2756384a278c4af0ec21d7c14b87550cce13c43aa8bf30a06141c27a940f19e5337e66f82d119c5503e14b84af089211142fd80471e2e0abc987882102e600b452e89fea513208411083ac8eab2fcc281850709ea1a146798e33008e01cc05082210eaa37d26b5c7f3056d2fcea0a940f19ee011c5f986810d0a38fc71c84f500e6028425a85ff086e10fc2f684451c52152429a930f104208840e08d6b07ce35449448df91c820eec1c78c2297e75054a078cf709ea01cc02380a1095e1d842ff875f089617d421f85ed088a0a5c3df87010cce3904352930f044235ac1f38df907762fcaa0ac2970cf64c1a669c6c70df51efe3b0875f095e334a387c7bf0e1e1b2a912c0512449504e3af94118d5216c439d53ab8ebe0e8c9d5540f8a0a38a2483ce1b09fe38a2480c9070ed62402983c7610ebe12bc983540d8ec217fc22585f50bda385470084af0e01502e2fe8d78a7c74f8c7214bfd8b261c825fccbf90e5a2ff24ccc9990e5a263a516ce350e9e37d213bc27715fa28b4531826914315026a0484fd0a063802a04ce1709f238125f9cddd1b7e112421f83571c7a0cf46ee8df9086e10fc24b8d81091a2fcaa03c7610ebe0a5c25686870ccd3b160388ec4a80b119c120540389ee14d433684e100024a62a00c17d0dca33e29ffc61d03d14ff612f8388a7f718e4242825ea58706cc93d83f3251546ae29591aa9e370e8c78d420f80de011410747ef8d324b0a3f4c53b007a1fa43f753f9801a470c9ddc3912021365e23393ba8b9f365c2e7527388ca49ca999c9fb266619ca9fbc77114394fd622c8238a7a301dc9d24ce588fe095a2d3c72d0b4d1b1636285070a0246425e6d2d119c91e9e03387a688ab11545e6447384de11ca9b5c47727a14b6623392d8941311645044447888e00c43638435066500169b580048bef22ac2fb4a2788da289a07fc07501fd45ee16e82c522f54fce0898160a7e316cc73053efa7de03ca2ccc3ab0b320ea29f7c023034d4fb622e823aa7d710bc1f34bcd88ba2f329f4c01b002203ca7d4c18b1f5145a676b82c922bd2da633c8b689c0f381c8b482cf1dc1381e1728e06a7cf3b4c8ae82d3230918ae315862d0c522eb29f2c68309a94f8e2c983ac9ce7051c09a8e72a27f3c2c0968fc888e711cc3394d2781f6349a094cdaf025e04a409b8e549c9305240a18e489cc301f42794d97803600440754cd38d5a199a2a3c54719a530c6618913f1b2e39829f0c2e3059245ea362d19509f6467217fc66705fe1b129efced91da613e476a53dd8c9e13ca9edd32f20aa0afa9ecc53b1e6d4f5616282db1d91347e234832f1a3e0cca6dece1905d6377467182d71b5936ce6de8db2a18f17d42ff855c979b11845e6457fa05208cc7b742938c820a4a0c9c57f032542e674d90c705ae42ba38ec37d0e3936f66de82e505d237e2705ce0b21712da602784d2896712cc331865b0e7a16e21b4cb6906de0da29dac6810db54d26721854c9f53160c7d44103a702040c4294f7186220c3c7b8531b9c961bd2946c67d26361b6a8b0c67909a53b0e0be820693ef12042419050852706bc1498641035e27dc13e8a0685270a4c13589f496671cbc5994ce199c24ed494681410296393a670d16119c1382e705934905a20b9c76153499c163b2c1668ee68cbf194432f48378a6a19b441b40db81b600b21bdc52b22924d242ae419386f6064a789c6811e253ea61bd8fa88553193c154527583ca05ca89fcc31025e04dc75151318c1618343048b5686d3287c1b48b688e3b1c7489f5109802600440904f9181e6058a7c7c46924e9392e33f84cc99a719fc6694d55887210bc1d8412b86f60ec2092cd5502563cdc0928ea2825704ac0988e4a9e2f01cc762c047013d3ac643f82529aab3e4478b813d1cc130c67c78d5521890e7e02387d685d70e7c61842df85be0bac75882cb05c63b12175c2df05d60b547624eb19d620b5c88442dfa2624f5416382df1d894f568b682c91dcd44c6898911105a63ae28b0d1611e6e04ec7515161828605247254ce1a18a338474d50b9a172456c8b082eb1d8142e685c8ed905aa3b4285cc2d705a64622686c37b031605ca654c67b04850a0e03a80771bc909de64f8ca9050609dc5034b03817a2c0a51ad3d514692ed69178d0d0899290619f833b217128d651a8bb506d629029eac36f27a94f5e32c864f0e412886510836f27ad2886510836314494f5e1b28b7296d32da41b58a249a3711d498c42898c822a6468d82710512289268dc9f704ee27f237fc3ad0dfe4a2468d53d586c60da45194a3586ca0d7c51a53d38c4624f2383c5e90e0d4f4631881bd04ad49be29580e124dd4f3e2448656a78706d423d93c2a79b11ec339434586be0d1218dc0c306354f2e1998051264d0d1617a8344a793106c05253c791124c4c97c854ca20306148809222a72b) (ReplayFast.packedGroup 6 0x284051806d01c2057a0f9c0a70d0e02cc94d90c705aa029a059c0a7016607cc2248e47014e501c70d86a11baa0b3c6db444983e602cc2fd80a7156607cc14b86870f7e1abc22441f3814e2acc0f983a3016633bc68094150e9e33da0f9c0b3014e1a1c14b81f319de50543df8cdf19ed07ce05980a703e6391c6ea82e51be107ce3578db28167135c3b080a7095a1d7c343878b014e501c05985ed0bea07cc2fe8ddd1b5a15cc89745fd814e501c2f685f503e6018405394070d1202cc1678dbf09c215ce41f88570ae614cc28e88ae8beb135c6a38cf68bdb337c35780a708922aca0f9c1f3029204f46f080c71a25125ea0a8d4683e71b1c053940703e6029ca038d47014e1a1c256875f052e2c1437a444981061124225843f1b660ba46de43e58bea17b432342d58d0e12b43af8297160907cea0a86a50de9029e14b80a7092e1efc33483e5282a0b540f980b30bfa38246ee80370a6a4a640a48b7c8bfb0a5c05384970f7e1a14421941505aa020c1748de71b660f5c6f5449785aa029ca0a8e1305ae0ba46d643e587ca029ca0a82d5052e37746f082d70d021efc6d643e5814e505425782d5092e1d7c14b82e9059e38e46df87ef0d5a2d22053c2d5014e0f9470d85fb85d237521f2c2d5014e380401b81f3092e02cc14b867b07ca387c3368535253220cc44985fd060e4d9c2fd8e208bfb029c70081f307ca387c29a82d5006e02cc3369299105e19ec25287610ebe0a5c84b889d0032199c35086fd1b6e388c16983a31be10b560f98497014e0a5c16a867b282a38041f28e1f0a6a431c2fdc7610ebe1a6c483866687cb029ca0a8e010cf607cc24b80b30ec21d7c14b80c70de234747108537120e199c34e86b507ca389216ac2d5014e386c6ea85fb19d6431a2fdc2d11b6d0b5614b82d50bfa17ec67d86810f7e337a2fdc0a7052e17fc02381f3092e02cc2fa843f088a14640e085fb0e024c3c9fe88430a6e356c62d8d71077e3622380c047016617d421f8519261e4ff46c180c71a1517f616a84af03e6125c059876108921d7c21f82971c72382467b80c70d0234943df86671bba14dc6df86a51c7a0d5c19e8519180d0b560598701110e0b5471e85f5087e14642ad85fd1b010b5605985f5087e0b5470885190ab6502a2fdc0730a320704050930f04420f9a16ac2d50d8e1bd4376888e85ab07cc29a80470d8e12bc24b80b30ec21d7c14b86f50d4a199c34282d51b9201cc2f685fb0a32208469f859b0f090b5603982d105aa373428c9374910f1c0425787610ebe0a5c67b8cff0d4a199c3428d010e9f1d1ca098d028e031b7472246fd8d121a6c34e86a11c4238946db86bb0dfa0a544434103a7561abc08145ff9c1a1a043a7940c83e7029c70b94151c5207cc0538e17282a38a425787610bfe112c2fa85ed052e1a1438093ab14591fbe3b093b483e738cc3a394131c69029e05381f30a9338a42a48e331bb20ba417382d119e637d46dd8b1f254d15266ec82e905ce33cc24f8df483e7029c33d8dd903e64eac6fa82e5059a33cc6dd85231f4107ce05380b30a921bc47178dd9018e34840fb8d351c6607cc5fd8d050e8a38d20f9c0a71c6615243788e2f1bb207cc0598449087e17b42fd8dbb06ae0cf41668df50e6235342cd8589181225b468c454989ae431c0538e2d0cf61d84224875f086e10fc14b869b0cce006444e8dd9066615246fa8499091e1d564d5876b1361152605381f30bda17ec3988f1b1a9a166c71985890ec62752053c1f3092e1d843af82970fde152433d869b014e199c00c889d05621bc4224843706661d5429a89068eab00642f68de11ac6003c6e182cf19f6055c6e2921f25ad152637d86810fde347c6a8854905ae1d522a4cd511af20b442a48cf69aa336fc3a887571b924eac6d8454981660b441668df9093e0dec71f81031aa215247204d799bba36b467182d50ea2373424f8de69a3f135c675c5ff0bea35e2483c9cd0ed6271a0f9c4d703e6382467589071c1933ae3f78d630d8e07cc704867b0ec211243af8437052e1a6c3338019055e0ccc0f98e090cf60a5c3af87610d36199c00c82b1055e003c6da80a7092e11242f68dd1059e33ac0ab93af243e347a6b1c4d70bfe4ba20f9cdd105ce0ba41688def19d636d403881f31ac5379603387f89af3003c2af4d638e9e38526a3c69b218d1e2e3c590c69a331d843af82970cf61ad43334bfb8ea637d2483c6f1218d1fbe26b90c68a93382402c882f252e1524355912f1b7d15263af873b0e7a16741eb87ef1b7d13c610c85d286f7014489641038e961d1471f40b3816613d408188af06f613c427f84fb1c0913c667984f719d50dee05984f5020622bc2788cef1c02141470b4103820613d42fa84971112501c721869b0db20dea24bc5ff0bda152c06385488207040c05984f1120e33da081c4f101664a9467985011c2d02ce059806d0bea13c42ff855e8167011c27884f5014202cc25686530cb60ac427a8437088a502494493091c36382427b8e28816713d402380a1086e1114059940f156502ce27a8047013e504401180a1086e111414b8821044202cc52e8bfb055502ce02384f5014213c42ff8449013e50441108821261e10fc0598107282e040c6f29419092e13dc6db8df1059a375224bc437087e125c2f6920f1a3235e46da8dd11a8e))) (q (q (ReplayFast.packedGroup 6 0x40dc4ea920e93b335bc00a904c93ab4fec4c5890a939b02ec69191d4938348a44e08672938f4a2c12949c389ce157a2c7c613030a163a349c1b50d25270642f87da864f0c84193844c93631a74381866692ff0eec1db9166877341b41dc905892c32584150897e933313f42b892ab0ff1262e054804b00310916739913e829b0534122823a92db187432348238c5a3ac432240198032208a124c01904910bfe00c82fe92a70064695494980322ed24a1c0191a2d0db600c836c9273006471b492f803234a2495c0191c05247600c8b049203006469d411d8032047208dc019023517de00c85f691eb00645a446d180321b42471c01914b9001600c800481ff006407f48dd80324b3a333c0190ccd00b600c802c91b31d8c2c48cb0917f13f445f8de480a301447a241bf8b2a084c0df48d1914e153c26748b98092133a44ac0a7112a339c16c8cda912b029c16d82e51b29214e0388820909f1a846b447e98ebe1a0c5fe420382ea080a3aac93306be24c2344c64f0e7519865988b89186d196e0b6922b085e483a15cc17d046d0a0e00c848705f60de46ce8d11045e111c731802d05060ae206dc461018622e206bc44108660ea2067c019019e036a065c01901ae032a329c01525fd17fe85c85ff1d4a0b3c85a45ff85d20b4474c45fd88263fca2fdc4890396104c42944b390be213a258c63d0bf50eb607b83ac895f167c86144ad890648f21d6ca411b8d0e7606e832c803300644b685fc86b3117467c42c788fe19ca01cc039058e0b6416e82c522d90b1e4f382c71f550ca608a835882430c5418791a0817319b43f4402b89fa1424777401980320e72013c00d27aa45a2010c48904bd00664b685fd153625b42fe93ff0eaa02e448e896d0bfa1b74257802b0042006401381211362179c30d89c1065203cc9919343090227344a184b1131603dc45e84b313850ca605283ef138e1184330865302c624bc04182210db623d49a1888904ca250a090c75501722364013801901da24744e3846112da17f44d880a519c2186c1f780830442270447a82791111030621b849c817324ac4b685fd0eaa196c2578021095a009c4d8861b11a24c7499184850902498425881210172055c06085ff0df61494194929507124aec1d6866385b60b1416e8eca8bff24ac468875512da17f44d8861b017203049918481090a029432d8653095a1bc44d0837b0d7217342e085ff1272198c4ea876b13b1198e0be89008bff008401581e10cb6198c39e8689120209940be85ff12a625243968fd881830084013896d0bfa1d5498e9323090a196c258812102ae194c06084f50d722252060c021004e25b42fe8755263a4c8c242865b096204840ab848124c202944d8861b0ca600ac06086f113420dec35c85cd0b8207842518689120205f42ff8fd28947431485982cf1d45030625784ad0df614941948389001a43d41718ea281730084013896d0bfa4c7499184850cb612c409081230902498421d80a508ca194c0158019095a0cb41998163093e0dec37882210142078427a85c111c602e47928f371ece3dcc2c48688817325b42fe84b1095e030405c8999094642cc1198ffc8947128c14a912f00d620f43c088dd0466059c82048dd8cb6198c39e8fd311ba40b24ccd25704664082471c65b0cc61cf44b684af095a238c29b8999241a474c3a291d0933312b48b8875122e5238e4718f510ea23d4a471c65b0cc61cf44b684af241a3ca47b688dd877e2662468c96d0bfa24ac4d8861b0eaa19843298019004e03cc36d892f0ca6198c05286fb22961c8467088e311a2237406186c90e223dea497c65b0ca6058c4ad86fa925724bc3b5892a8967170c0f084b2936325b40f485fc8eab26c43aa44b1895e12c495c49e7a2b60b2c8c444918922124c8c349b18ee61ddc4f949ab88c64b6a4d0c46524da4c8a4c7c36b1e4517ee08885fa92db1dc43ba89f2928f14dc29a8f3a92733f8429a8fe6924743849ec90f6920f02640b048f99ad6211216ac60d05a917fe2ff898f036a24e244ac4af095a225462e84f9113b14047784895895e12b48e585ed23cd222667c817d1abd0b5613e888883e70b540f948898c8a4924504487f90fe19122cdc6210b35221e1ec80a4908711ec99947ef82f6081a3dfc0b527d91e2e0538f188f0b184c38c92288b1f488c996858e8e9f023410644c1882213023a3c3bf237d1c0616790ce8dfb0dd41fa873321951b161fe82b522dd1b0e8939115059e3af21f1c379082212041f14689924623e413d826513424d0c4a3468588760cb2334c48d2321123e247849109264612247d0d1091e43022ffc1b3036e25222fec9e70ed627b22fdc48b24290e7631b839c8beb18dc30145ed8a0e37b22b9c53921c9152670393e6898716242614497879e2afa224c46724850eb636293de8493119c12442d585ba0b52170c8af01c2222216ac1f305c2461a0f9d1c105b2467a081c4f7267a46a2059c055014e225436140a7814e02cc2a440a78206029c5598437088a147437493e28207029c16a940703e61aac55983a317e6040c16ac0a7280e07cc35080b31c5107ce05980a7280e07cc24b8e2883e707cc05980a71c6a2acc1d187471c6507ce05394070d3a02cc6ec8dbb05a238a2059c0a71566222402a8437088a02cc0f9851f262e165445783ad0442) (ReplayFast.packedGroup 6 0x24d620a873e92670e8c82541e7802a00440f34931845a238c2234927956615320f9c1f3001904860908f568b4f18bc2d347678ece289a193c0a7064d0efe23b83be8573184c15c40db8c2e036a028c0a700a11e160c28784898700fc26145ed8a0617b246fc00f11bd05463168150924b029c7cf429d853a26c2429c52310a5247e1089224921b13f46f249038cee4bba47ec63319c923b60538fa491d719ec96248e9814e364246fc6a727b50bfe48e82fe8737029c1cd48d388be2c1a0a8c27502a10bae05382ea9013327c57e475588ee353a3a0c43d1e9a08bc11684ef019e00b426592928e7b18ec5c245df81c2177a1cec46d07390eb61d68dc71f260cf47c6472788b20f1a1e9c6c301f60f4a32ec29d052e367a2fbc7730eee27ba189cb311e760c4c79683111e610f0e316927a877f06f471843b981ee0572012c0bb0469007e2fb83c3004a120c24084850cba007c01486650e7a0efc4b3894f12ea0d7c1dc8af703c10ee614c83b9082e1c9c48143bf8cca0094240865d0e7a17dc1e18483090a007c01480a5082e07841df875505320a5c397874111d606cc82b82c520c11d0614c835f056a23a40d99060877f1cbc1df4727856a06cc82c43bf8532459c83682b5126606cc47543b98e4e0efc1dc9062877f0efc4bf915a8e4f463c4bf906c8bef009424089950ed6264a1e1c0250906120432a8665052e17dc39183c312b225dc4b5835f0542449a1e1c02509060f0c4c2874112cd0f0e3b580250906120424283c3126224d449b872712650f0e012848309020f0c4c28967132a1d064ba872785320a5c1af82b50542441a1e1c5f7004a120c24083c312aa25a44b5845706ea0a841f88395101220543938a4112dd1c9e4b5865d0caa199414b873d0e5e1dc48ac89710b761c9a1e1c75d044e0094240846f0786264c4b293c113050f0e4c1802508de205c2408741004a11bc24083c31326205c3978d4f11f90f0e33280250902197439e899306ea205c4608633004a11bc14b8a410e5e0fd43b483c3067a44a42e189608e831dc44c8872f07ea0dd498c46c38c5a09d469345f7804a120c240848508de2ed407585f713de260c4a5899312e61d741ba8227273e205c3b88a4117fa16ec4ed45f78e2632c20d2c77113dd03063b589e8804b030401281a50cba19544ad8cd28537088405241a5804a1274052846708c617dc0d2829b082a197432a8665052e1d8c4c187190e8a1d441c889d10b9616fc35c874122a90a6e3b18983124e05ec47e41a5802e00a45da829b043e069214dc299052e1d8c4c182a11fde3fb41678e7681d72c7c3898b04804b00c491780eb123e118c32e86550532199414b80a5004a1054391890d1306255c20c871112f6234c361829905360b1433182db06be3b345a4896891a725dc32e82990536199414b88d306be25a41ab88df130a1cf4476490d814a10542fb890d1769243e1688eb8921b0a8432e82990536199414b87130e32264c4e888d306be25cc1ab88df0e7a27bc476c72f1d7d237e14c8297059e0ba488886f12225234e32e865505320a5c361ce190b961ae22fbc6550cca1c8c14c829708331b0c5fd916505923b72012c46708c619543328723004a243c4868c0712c5009649285f708c61954332872308ce197414c8017052e009447686b90b8e170446984190d86237c5c48cdf1f2110664b082a112ca23a420c895e91a7118c46948ed85320a5c47689818cc63862476c4630caa1994391802908ce005c0d28299052e33bc36188df171205ec47649258bee199432a84630e46119c492846313022df4469c8ed11a52df65be896385320a5c4b14b7d971209f4603498185320a5c4c08bfd12c70a84361491f8cba19544ad891e924b258c486491f806248bc23184670bee029462d8ce7123e24924b1c96304fa23a2492c9650caa0a6400b80290cca1c8c3898925013206945be900120160b448184925802e007c9ba491f8442195433287230532005c00f8029052e06940508ceb123e2e241508cdb224d247e1508cef02f605fc49285c7123d33be14c82971fde3fb41688ff699d70a5c1508f8a99cf0884476c46308ce243c47682650c9624d266fc26504fa2ff44f987131295316e00b8c5a99b7454c16891148bef118c32e865505320a6c14b92950d72336c4ab85f721524274378835f06ae25a22fbc957052e0a6494a8017053600a466f82c5061e0d7c85b8f2f12d21bc42fb4cdf852e0a6494a90af0592148c74d4cdb852e0a6494a8655053619943918cdb0e262ed415090a9213a1bc41af835712e5336e14c82972176433416290aa99631dac4c240eb806248bc2338017004a048c0758ce1014a005c0918c5b803e088404d4c09a2be0b2c8cf4c078e26249a5fec9810e26278a46fc8df0e26234a5fdc2db058a3b3a5f9c7350275269e4d3877313dd2ed64ab871312c92e26476871311f92df64ab88e902f624325a4c6f106ad2cc618990a9061e4322189c3150626427258fc9830e322742582c71112f504ee1ba9384825336bc0948e491cd604ec78e48ab817e02f4587435b80ea01f47a5411b86b622ac08d40ed803600440764abf8c76139c3944a5d8dca37fa520c1bd07ea1ccc23b921c945b1d6c308882493e718e44b649ed82264cda4f3c48b0222096a29fc60f096e14fa4eac4670c3e)) (q (ReplayFast.packedGroup 6 0x169a387c7210e1e186425284ab0b9a1dac48286cb8e2209e436587a48e1f171c38747238ed62542390c4290ed6254425d892c8cd726bc4d4866b0b82268a335c42912760b8448882250cd618bc35d45e5844e12ac25485e50fc2094a380c227095612a4318882510d21a2a370c6190c2a246a365d24b0f9d10a611385c10b8e173421488fb11ee18c447f86bb8c221aea239c17d0b1910a62e085c70d96201c37086310d1621c43f08473036a10a438089d30e1f1dac4eb4701844e12ac2548a2d0c1e184c4d489c512523d54470826d1a2a27c2214c6310d1621c43f08473100e089c25284ab0caa1d6c21489d3135219cc2c6826502ea48d449446e1894a12ac4e789dd0da31c44308858a8d97171c2e088690d96176434589cf0c222772365c5c70b821b2c319863113bd1b2e43482270d16273c4ee86bb894a12ac254875b0e22492c43a468b8956129c0da85a28cd7171c4cf4667810e10141064665a40e1dec90387750ee2325232ec31f05d5196e0d18a82868711d415a83650685195625484ab1049064e03c887a82433dc409041438286064a312c0490a4219e443e843d09a5069e025935f034d10fe31c811d86da097a00cc63f0a56189408e8655087e10dc12f8019241d1956114865b0c0517de33a86b88b0f0b3c16d91168ae711b412345658c6e20c22aac06b11f244ba28dc51b0aaa2a440c28ada8aab05ec0bf8b468a372c8c55e817d18650f6610c83d90835144e0ab8dc4802f005c49844e5802e1d0225ec017131512ee00b89d48507005c14140cb802e032a067c017019d006600b80188493005c12443eb802e4c1a17fc01705fd0f7e00b894286db005c1b643db802e24e21d3c017125d0e6e00b892a86e3005c48e434f802e240208ec01702390a6600b88f4852f005c4d940ff802e1b42075c01711c502e600b80fe80ff005c333402d802e00b202ac36704fe2a32014ca5f142a09a451440178caa0a64332829700aa005c052841701721c8c11084190b9203aa00bc0b91536005a00fc3eb059e0b6c7cc401780aa007c232834f093a120420d88a50caa005c014866500fd0d3e0528054861f07a428c8f4a85c318e45e2407f834e01fa0d2c733000902e605c81a513c50b0630d85d283ef302c0fb917d05923c320fbc2e305963b3202ac055134d064e4a38f348287248c4a385728183101c97b40b98eea030202ac5f700a902ce397800480ff1c8432e405d86ea1e1a02ac76b1359010689b8602806b0a944a9400787be0f6c2264005800a43fc02a90e9000e140c87d4007806a001c7554035800a02cc87f4007800a43fc3358007006a010485e807100ba440c00290ff1b0e36240638681008e3c4c8678f3f05621e2c2b2832105ce1ab486e90f30736125c0fb8c99069e3e5a02ed0cf000a43fc6c38d8905d20b4416e82e71d5642f485690dd008e15941604007800a43fc02a90e9219e0ba416882dd05ce3aac85e90ad21ba001c79f87a3017213947cb400780ba361c6c4828d0582440c003851921e5001e87d800521fe015400390e880bb433c02e8eab000a064a02ec041217a01c400290ff219e0b742898047215901661bf93888083001487f82d1219d002610b89d8800b001485e82e100120174755805521d219ec0238ff121e6148c03f8feb0082088424f80a10d724414036869b00b23e5c7a491028083001402090bc80ff001485e8731008301fc86e400989ea0024856867b00823f3c879404180aa010203fc2cd219d017600285548077205c09d400980fe00160028eab21f600ec00484ba807743ec7558149219d00260028eab214a411402e805521d2141400486bb1fd600fc047879d249a0164882803b1e7e3c6c1d3403b80aa43a429b803b097a42b42c383a30e4900260028eab0d763fac0ff81f121ba429482240059b0e23b485680050012433c0af82d922964372004c0051e7e361c47690ad00e24e9486790fb061e01548748143001243cc28d837104420b6486e4005808600140ab8523108100160218071274a1a846b484870d761a2c37680048d17361c47690ad214a1a2a35dc6bb10a63aaa35dc6bb0e620e9e1d390ac8d771aec25d8eaa8d77361c47690ad0d17437416c90ce8cd742b416e90ce8977437417290ce874f0b6c86742e1874e42b2059c2e9219d01fe1d390bc80ab433c03f90ff05c242b402a84bb01663e5c036851f0a270b9c28944bb89763aaa272c00f22050b8603f82dd21fd02ce03f90ff01660b7485640b38d0e015407b807f21fe361c25d8eab09ca01c4059878b21e61a9c033910305c213d43fc81f7107e3cfc3dd80c7114200d2170cec505c2057a272c07f21fe0b4485e44bb80fe064e17490fe80ff361c6c490cf032643cc2728eab0cd636246c384e51d5601fc25d82db2159064e33c81930d361df20c9cf27032601b403b8eab0aab1c0485e4513a6ea43720c9c193219d12ee02a851310f6155421e8e42832712ec85681931d56361c492866b859e42f20c9cd87124a42f402a8f7d0a4221f447587d71c86433c234866b1f4e064c46e92de8cd70b3486e44bb874e42f4867936f05b63aaa1d3c2c5219d010687484f721f5001e29a86bb0d16140c33584a50d96500c64b8041097620f4003803f215a1c3c7f583a722091b2e35d882f1066226444986e10ed61b2a2bec57d2355) (ReplayFast.packedGroup 6 0xc0e37088330f66179413c8e0f0faa22ec24184610c3218dc37686f90dee1b1c33a8765092e1b6c181920b06ae21e42e387111081125e36380310cea119488f82fb24b212b436986a119fa01fc3af84968f671ecc423c76b196d1ece2f280bd0f6621342308619108e1dac60c484784f203ec423484d8ed62eb2423c08706ca05323d9c5e504f202f424293fb03624c8c078846103d2186c420817d28023c7c1f787b3035121063b58cc08287050c49148338ed62d823f6c36105ea234a0aac08902a91fae3b58c8e8f770d2c3c192548f472a6c370478b8c3227ea262c6d909891dee1ba8d1a8e4731ac39f8dc1000902ce0598c6c8e031dbc66546e18d963324368c76b19951b2e3ba86bb8ee23332345c36b16d919561b2836b177118469c082bb00f62de221fc61f206e483c0258489087e02a493145e595021dac53f40b38e7e02ca2d1c683099914f6254921486a314ac93e40e589ce14ac6cd40d381a6039401640998132058a00cc119003108e611c877106a112ce2e2838884730d4411c876b13c90d464f8877506a112ae21e84e5045e08b46bb810f106512a608581050059129e0859054894b1204929442980e64f7494d43e7856a08fa1a8c9eb047308e43688429094e1c04496861f106a2e5c05a81750f76129425584a9096508e61a882390da2277a1a8c6d10a7a18c42d18351036a24121a8c4a70da214f431885a3037a265c24081b10e02184c11284150c9210c44f8835107cd168e3808613044a1dec3ad89f08a7b1b444a886d10852129c38084850a7a4ffc3259233139623944c380bd10c247d4904453d894e1c0448289f10c961b2c472450b94464c8a214c4290c0a07a2214c4290a1626f4214876b1375142e0f482390bca14f430e85e50caa187c2d1850a86a31d6c39583508bcb18744e5861d0bca195430f85a30ad6129c38089f111ca192c30889508bcb08e44ef45a3844a246c2b58840894f08e432a84ab094e12a44d185a311de26bc3ae862f0bca24ec31c92a913121cd42d0886905c2191c48886050f1517961138655135e1c049ff899b0c1e1792308c6310d75168e32a82391346168c48882250e02184c0be84a50956163442d89af095612a43ae862f10e5168e3808655094a12ac39185a310d2201c2c686111351168e11c8655134626bc31784ab094e1a2c2d1893b036206dc31c86e08e47187c380865502ea05fc55489788e031b4454d8723125a27c430d85c9120a08e44ef875b0c321c043d147bba7fe272a1a8c4ab094e0d42391c9d70da32a6c368876b12511b8601089888da31b4411882250a164ffc370472188fe1c3e13286728da308e429e45e58472195428589a28a7b1dac4ee450b8eba12ac25384a90c5e1cb43f642398e4208e4325850a884b1c4406d42398a7a170c11c842502fa1c3a212c2390e4214f436886170b8616ec47b894502f609944be89d70eba18cc23f85e50366453c4c642398e4214f43688617044a170c2dd84ab0952109447b894504ca275c3ae863308fe21cc2f287cb03664fd411c898d12fa113c26044258a7a1b4430b85c3094a12ac2c6885b10ca1f5438784250e462532387c8ff0ed62412212c53d0da2185c11284ab095209943d28cf9084a21cc31989f08a1714f43688617044a142c2e185bb094a12ac25488db118e1c3c0be88cd0b1a099442d88650faa33e421287bb11c91b4629e850b0b8616ec25284ab0da2236c463861302fa163443287d50e1e233413287a511c11c3e2dd850b11b614f42e188c702fa08c439084a5094e4fec95085b30b6a075c46a88e50e5e474c95e90268da31c8431a896d0da2192c4a046d18a7a16ec31a896d137e184c25284ab0b8623cc0be858d10ca1f5413287a5138914f628586350a7a2f14464453d8c6a2f14390850b0b76195449088410c96242449686d1125112ce307853d09661632368c6330d75142e2e185bb27fe1fac429870f137e23cc2858847100e1b444e2470f90a61fac39085c30b761294254870f11ee142c423884d10c2248441a80b50a7a18544e94861894a12a405e86170a791c3e39084a50956183c44c88610b1a05d491a88a10e1e21d2450c6d11251226642987eb0e42170c25284a910922144285853d016a02f441a88e690a71fac9ff87210b8616ec21484a5095226d447889b90c1e26ec36586d1122e218442988348fd74ffc3f588990ad6271244cc42913751fae21485bb27fe1fac2e1889911e21b2c54d8916913310a42dd93ff0fd6170c2b588f30d962a6c48d47eb8fd626fa449c61d184d21d630985c3094a12ac2c6817d11fd1b4625284ab0da11c8632a87211351214e42880b50a79210611282271192244432589088dc31b84494861713891dee25584a70ef520ce265802c8ff3013c90c47a3a6fa254232ac7730f450d4632a83508a17129425380890a151fae2b589b88f7718cc43945a7899e133400893dc831306241ed44298852169c3d1c77713e11e2e11288248efb1c642c7466b8e7e06922d3c7730853169c21488e50b4e10a43b588e0885310a4325866a8ef7195443485a2885310a44a884290ed625323a0d2a30ec91c863b589ae8d97186425284ab0d951c3e30c84a509561c442c545a7885212ac25384a90cd61c3c4a689f109764fec3ae89290362171c11289d30c2617044ee862f0fd6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119424e848502321f540c489250ee21dd443f8c1e87670ecc043877118d2378c609425d8df21bdc2b0867509ce13b435c409d813a233c232825d107244242c0806d25664b9438188d315ee0ac22c0c25d0b8a233c04e825d107211942c0869b0de21ae4480867b065e33d421d92528b03233c04e825d08ca192419b81190bfd097604e88cf08ca0974036809b25b6442215cd17b181109764678655014a0464467809d0aae245c479800f0ab618ec23286410dd61274670843b090a02d493885bd0b021bc435b832f06f609742b6890903120ecc0d9808705722fda12ecea304ba41040f88fe48b03149437d86d7053213543af85812212180c9ce862691e7233c05288cf08ca2c5408c809d0c82003c47986f10bfd23ce20d86eb0ab618ec37d86b926121944480867b1f1e48e425e9340918b1dd465e4703a5024b94196409d813a233c14d83d28a631dd43b88af287671dd457143239daa3b4c76d8ec102063aba04ec32307a62f34076863b269a010c29889c301390c8e08c8323076630c2191cbcd016a233c9ce81890c5a1bac48b86dd08ca046437d829906461b5c3af8581070223cc2b687d5123a248427387df125223140418fb112461cac381844d08de1da415c8c12870312041c048f38232217447949298a4a16f46fb49218c5a2482492c60b0c121dc465e49238c7605546d284ef0b712486361927b17ed2476571876b15c90e361c693ba9237005443949178062049c488c6c712b9243e38c8ba692133a1c81f8905859e40f2480c675255d23762f3931e888311040b988dc91ff194491d42b986ca0ae2097cfb5230e04bc77248fb9b0a20e405148f98322055202cc1d900b123de0bf8a8c91eb3e54866812f1d5123ce86290f505a242ca3eac7710fa923c6971833291df4d0c46748e78a4201b4972854c91c70bec232932924590f4e08c8c3084bb238c12e836507a5238604388e091cb1bac14c485da0a24e0499782bb271a217243fc62d10fe1b0a471cab90eda2ada470ce190cc6243c75648db9cae0b4472648d58b663d2a469c3330d020cb2071c57b01c5233e3208664919b48fc9cd48c986ea05ec9cc48c798a2313c25b8c4c91770dc4276883091431dc466343359a7a0cd2073c4cb01ce153244ece4306611de6116928e81ab1de406a802c80cb019450b8a0102f62942426c8af0cf20b7a15ec081109a0af432784d4913301d492f4877a56e16e243ad2f5185e1c446154873870a19649a543ed86f20fb23bcc7790059213604091ff0a491fae62e85ed113a472a3eac56f0ada32723bcc8dd26a515ce28785b885170744145415581a20552071c46d0bd2160c2b9920f01c606aa380c2fb06591a2e1fe8d1a87b71dc4580428b838e00b212ecaa10eda2a7a08cc119031209d40e6c7710eea2a1a0c4c7710eea2eca08cd343119e046414582870ee22b6208cc68b10e641ac21c825d039a04641ed818927111a2e345870105160a043b88b428e03233c345c8390d164fdc13e86d18ee22812345c281050e1dc454b465589024c8a15cc6c301f63f2a10dcf731ece16247924211803a13ca0aac0e3005902ce2f280b302aa0ae410881550166179498e8365182d08463ea8155816605542f2821104361fac32a8483014a112420a89350da2001409f81450e021a2c133836b16111c0631c89f3276603c472d46d186d61de2181cc8f0e5e314a10dc7eb263a02cc0aa87eb08ca192439f85e526861b44181800504ce1c040aa80b30422029420b85e5119648d443a872504362132430c37507ea4e52426c84d028a052c784484d9d52052487c421181661794108877510830dac5f1477990c22f9a380c36516311b461b28b7486070d944294211842202cc2f28775263a0d9460a421186061de438040b382aa1794368884d113208445d58a9b16be099c052841501650846426889902aa1b4443b85e5097612149fd89f30b922d7c91980f1108232fc6228185014a084479148778da205542f2884d113211949a1864901662eac133887691331b443ea487795362d7a11dc4590475213636888338d763322368c6d127fe22640aa87eb0da220cc42685e504ce029420b88a510ed226636887eb106608c40aa85e5090a4d0c2e4923301e2210443a87251eb520ce44c88328fd71ddc3f5489995361b4243bc725219a21d63898711187921ce23693b690cb034c92247a38e4a43323c4c7890f451b463ba86d090c31cbc5e3485b96662d82429cc190e5e2fe2420c841017e02f4584484197b202ec5a943038eea322a0cac19501c650120aac15527fe1b820aac30302aa1f5664687b38ee633320aac30315d61b842f287b302aa0d9460b931d05730dac5f24155860632d457586e10bca1f545d582b9182e11245af80bd0c2e4c745f280f11b1e1f443da8155194a021c3768e4f0a461be215ccccd19ba1f643ee87cd0f6a18dc5e282b88fab0c0c65a86e109762d7c2f280bd268634e2059c0b319991ece13c826d16be12ec5d542b996be02f415c8155197e171c652470d81460b7a181c77706050e063af8380847308e43864177847205da3c6c2390f191e8e11c88768c9b08e4326478984721e223c0c2390f0110fe236843e86070c0c3b58aec86071e8c18187ea8ecb16448d546d398be329a0a9c08902a50c0e37093ff0606211a256c4632485) (ReplayFast.packedGroup 6 0x2a6c5578ab9140a2a5c579845d0d920bd41b0831c8e371c6c49689510c9625563b58a9e92a31c6c4968a9b129e11fc319801301ee09543ec87cd0f560f6e3b58aac8027057c1ed816127d2004c18780a0929f1dac54a42bd85ea0af24a6c72d15d524b65578ab9159e0d7c15a8cd1215e020c9c081608e371c6c8a7848124a61274227876b1259252e15485f6912f1bdc37c889725b924b655b8aad158a2a5417a835f12591c6e2409253229e22945578af3158e2a5c9ae8ae88b1f1c6c2c749478d3a336435c494595261dcc3bb8af2848f392c88786fa819711ac554818f0196091a496c2a11257030c7fa87aa92430de41d849178226057a488ca8f15a6061455d48ef91de02fc05e8a8a91df27d406189f88f330fcc387c70f13f51b9637289fa8bb7176c3cc4823836e06d45c343dd87ba2c940bf8b5087bb05ec0be8c3a80bb01741ee46e582f6102437247d380964fba19ac46906690fee1fd87db10320f9a3d4ca090e1f05ec37246bb88c21b2417a831c8c570d7c9344609836e1cd4913456d85420ad484d42d582263e8a11fc47d0ed1017611f80810c821994365805d0c524e7416a456992561db448842d58c82199424286cf0c8219943b88911122e0b542b6892080bb1b2c32084990c5615a402e81a10ba1017624c86cb0c5615a43b8891708ae062436581b504e2089c320866524a61124237848102a219cc0f2890905ea1f646ac805c8ad3062413886410cca182423186bb098215a235dc2710eda0b1c6be892a8c1309c432086650c121aec4888569122e27ec0bd84810fa60b543e781510ada1f140e6892d17e20fbc97946bb8eda11fc49587a9110508fe47780810c8219943ba823f125611243ba823f1256062435d81b504e21904411423f8eea19043328609263a062435d81b504e21904332815108f61f4c38787db0f8a2064441914f03ca1cfc3b88c730e660ffc836820b059e08fa441c771122d208e304815108f6208c2b688830399059620881649287021c8a14941942e1eac51d493988122932180c301127124ee2158392925b09c499d48c58dd61be2182c111060a279a441d3d30ba10a4e08782928513021c1fd820a81031dc4462808104c20a22149c09302c10a262988081125a220c14484490525220e0c4893b125a027424c856d0c5a182451c87b51106191224cc771093124ee49681cc9273121c96049378cea1b6a086c1151569041e083810d005924b604081150dda05840af892d15ba24c602180a0925f101497b492d822a34b2495c77116cd24a608a86ed04b9246e24181150dda4c0c1edc15f02c2010c079428788ea0a1a1a2c27104fa0f6a143c2b50689020629888cf0102246c14389218c96073248dc08111f714c41388188810302040a8c7750ee2307a040c9250ee223140408771119e054404e81cd0a6212640c488fb273a244247dc0bf0ada1eac3e887b525f905463b88081013a07340a8849889cf06cc1ff89c6810302041eec77111890c763d580c31a450af622f86c90eb61eac06187cb0fa2377c1ee87ff0639020646780810c960622129c77516e1020629888cf0ee20204129864109ce15a40d0890906be0ad415e90ae8ad318b448489111afa49ea273d3c904a711ec3168481229e494c29889171222115c3d580c30f961f4416a92110ffe15a412a8253271e03dc0d884e71a5a1c0c39b83710d6e1bec3638bd0810314c446787710102246c231849911f62484491d25301ba10ec0528d57280924863168911121249ec0d987db0f8a1dd41ff8ec3198d23ee23d8909036623ec2de938e9237020448b849912362444929843b11f1246e316817b258624263ba8c72810311ec3168481229e494c2988911122e24244fd817b03521f2c3e782d500b248443e2856904aa094c9c780f70362139c381808109331dd45f640818902119424c83ef041a020c1eb8080922f1dd462549118eea2d9a484c62d0b7a4e3c2b482d491f715a441148f988ce03741ce93cb280923ce1fd83e691cf11f43ae93c082bb1b5c66b408182ba020407548c995c212dc57447ef88121fba455c8ab143a030c51f487f8022246a43bc27510fd212e11693a880ab0a1402a42a3807e4cfa00fc01f0545210e23688f88d33116446445558d3215522bec75f0af9122e23c848a8a2b027405944298a2a10a2289c06d0a25130e33884c2891706dc5f9411b8916046a3eac45d13990a0e23482828fa7099442147a984ca4cca2c0c47f0b011c0e31d88768b03139c31d92110fa6095412980f7036234b495b86dd1ada16e2251c17d18550f56075815e87a700c4488844681af240437d409d813a0732022c047008a035c6b042bd911e4e0464c82bb0bae004403d82bc8767217431d888f10960f542dc42b98572003208cc8af0f520cba04ec8cf263a233c232809d07660f4c36c86fb02324b6c473411987a6171404e88cf07a6139c1d986d90df64f4427a8465023214c404388ef0312368c74d8e991d4201d41b28699121206cc2aa43d3919e0ecc47d809d0db237ec37586fb001e1ae433d80270ade4e3a1d9c09d157e233c1e9809d0db2028c31d82210e523c5c939409d919e119424e8481090a02946a4809d0b0235fc251856d076516062e285808947027446780a508ca12742408d49090a04646bf84a2813b02746968581919e)) (q (ReplayFast.packedGroup 6 0x9d4368409d813a054423d862d01ca16f424c81cd0a624e3c1b080fb02a503960e680e50c16181c45040e58c5a349c3ee8805013a03ec040847b09320d1c40f86dd01ca4e3a1a3c361068d054e2b7815290531e1c0c44343812a0d0a413c2f506be4bb240fc56f10ed203e21d842f25be145204cc0e10132177a400c5df0a29157e084855e8fdb18ec9c344b9897200cc2c647d58122042c0b047878f0e220a382c705070918fe3888b26803318fc233882d0032455a181c72d06051ec63998a5a8f2f132441847878c8226ac33247858e6631ca3bec05d0a611c6e1b0871a8ef32afc9c747278a56132463b93691062064c37a45df81c21b649a485de8e471cfc0028bf90e66214a264c6eb0a5615f41b880ff0992452238dc2f50fa9154e07086d9124e177a18ec37508ea4e7c2a9430b8c1e0c2c1868a37101e204442888290639185e21983048857115c30b892b08564de2387c8db059e0ba47a846f388ce4ef233ec90325de19f43794707a626425c37946ef838a4d1230ac375056a2dac0de87b0823b122408e42d78c2a3af48a982d7222907ae00a801103d5195e77490d903f6404a30ac61505960b8c7674615a2fe0b24787460980fa078a2f0c097012600b20b4c169257917769c08c9902b5176e1bf886f0ddd160631985808a9718ec14585b886ff18bc30443298dda0ca20c6c37f031a4ce229fc787102e1a2a265c779019d0c2622b880b06121e1a253c489094e096c265815e8a5b05ec103852d0e1d128660e82b518e1069639184a10e7e0694638452d8bb61f02265c1d5019d128639f8df30009126e0d9847d87fe5002237c4cb0a950f563c2879707a910862a6854f099614b401643958c664cd2047c4f5011d070e21090ca82b3070c04a815886ef4d5c250936a847312246bd417782ee193411c837707290726087802c8387195c4f6843b038607241d380eb13fd05664f6811303860724075815887b71ccc1fe81bd26ae491c1f343d588b24c921d2c45924121c64829435ba4124cb43c2435785e60d5a1a1c09100590c6e0c5819b00590bf617e89fe823315e43be4013823244ac4a28013123a0d0c25d934301e20e9495093fb063623bc2e085b50ed6280c5668adf0ad61cbc7ba431b8b7612ec18d8af286872a6c1a1876b06b50e96452891d074a1dac54d834306374d0c1308a05155e2ae4364836106350e9654d8af30166280c5738a9506b602f49fd81b1090a18bc4a6922710d221c43e6881f24122b14231826109362adc1f7841107ce2b321adca03153e099c54a4343940a2a5c1338aa08027251489581190026192c1a185c1071224742dd85c1048e0d6c2dd85c10c6a191c991843b09021dac98e8465014a2adc5738acd096e1cbc35982b50bd20ecc44b917122ea1bc4654832e86b718d4323861f0bd216ec2e082470ed602944948aad156e2b9c25b835b229e2b341d982b506be45721adcae7152a1c940d48ac50e32061480f43438c6a191c30f85bb06b64d0c45a834315c90d6e2dd85c1048e0e2457286350c8e187c2f485c10b7602944948ae915e6232455c83430e224c8c2408acf0766225c35982b50dd645c4984917280272514325835b225625141d280130ed62b8a1d2c8a50ba60a4c0f485e9153602942329323087210ec24083db03ca1cfc075817303520e941d08d0f065e239444b4013914a07a454d83d5229e225c00986dd01ee2554237876b15d511be3b588bd15990f563b58ac515d62ab454a83d515cd108e3ae872d0af2209c3b4435b928a192c4a2835b22550f563c2932d242d0d6e572863703d217ac63a88a515d217a45798aa115da2a6c05285d30e220a4c1a18465264610e421d848107b6079439f8acf01d606f4399817326ca42621a1cab915e62abc364835f063718545748aaf15722a5c38882f506350c7625b85e10a7d075e4f6811306b63e8c98a8f4a829b27b408993f300de075c1ea4119a25625140a6931d023224720dcc1930ac5046608c8a9b03710c3e0f4870706e106e60dc830f26862552187c6330ed6280c54a8ab71a4e03ec3ec87dd0f9a20141e3872708462b148a78343159906e655c8a05152e2bcc30b8e0f0f961f3c908885f268607a4550861b1a4e2f3c57485dd01661c442c585c111910466991848108764d0c18e895508ca4d0c0529323087210ec24081e90bd20f6c06c80b515360c74452846f0c6635144a781190ace1f2c908825501ee05847a5830f0371046655b8ae7159a0efc15a8aeb0b82046456f84b721610f6e196816302be234c4ff804700da478c1bd802d0b8249d218ec8a52686119455c8aa1159e2ba41df8aed10ba170408c88c9056a42c20a6c91d029a0f6c557414d928a44ac0a6831d08fa09844aa447d829a11244a787ab0f9648444db80f70c6e1bb42b186f90dee14bc49b431d928a44ac0a68449063a23bc54b8af30d92377c37687110dee1be457485c712950c760a684491235053648e871b125a2a6c1ed87ed11de25444a789570f561f2c400845d0c2e11f417a8361063a24ac3648a9f121603dc45b814c8fdb18cc4ac87ed15462a2c55389f901f6349c3ec87dd0f9a20141e384230685256631987ed15462a2c4fc8d270fb21f34393914f15491fb631989510fda255e3b58ab68fdb349c3ec87cd0ffa1eac3f68a9492a31dac501492d8e36) (ReplayFast.packedGroup 6 0x645418baf01f600644658cc327060ddc6374185848a0012088c11102a34ffc08fc0191921044600c8387192229942e480191922320c64485cd18f61eec2b584b70e4a21d48ec40fd98de03a607d837681cb05fc0bd8b5c813b061447b4019919e006441482fd013a09d457b80fc813b006444140818d420fa200cc8cf0032020417e8275273a0622040c019013a0734140856880632c0c5e440198c82199404e80310a2a126415081cd06d600641c386ed0e0e4272018c03101ca00642419253023215a2018c6410cca00642248031119e4c7400c4031813a03a40598111003215ec04086210e7a1bb4942852b0df21b1c36a8d9b00620fac2874111813a16fc05940e981d21df42b4801902220bf418e87cb242214c4163811f0311044617e84990c0e15a418c91d481d315a417e860d0932363c3e688810616172c9c740198032233a02ec35910b500660a8801900ba14c41c3811108ce03a49a193bd0c9212641a386110ad904460749343003244c417e856909320d9415084591cca363a074c01900ba0bf40c485310d8603ec3ec87dd0f9a2014074849923aa152c2b49383068d03a604e84650a2a19240888346803303a400c815081d303a412d401984b6006412d82fd0932062422b82a10d861f643fe92870c550c763068d8f14121bca185c6290ade191212dc2fd0ad20544185818904b614c450483198f9e1f140bd866684b712142b48225013a20e49a186cb09321c6c363909f04b60d1c0d8831c86171b0c3ec87cd1412488c29880e50c1a172c40f938e85fb02740e6428b8f9e1f1433342539f923e1c2cf8fbc84770a8451d410b87e21dea04ec23b119e042c44184ad013908ee11d80a5119d08ee1f78387119e0a2c11d808108363d542a984c3254215a424c85310312183412982a1141205ec9bc862d0f961f3c21392110f8a095410680f7011a1de2135d237261108ee467828b10724e441f78387068e06241ba823b1eaa154c2b4849904d60d1211dc8cf05164e441a3837507de0c2c17e856904760a7c18c423b919e4e44185892510720624316834708ee0bf42b484a70932119498e932308760cb419780b504761f2c908825501ee217469b825c894f233c9c8830b068e0bf42b48375068b0a8418cc5730b7e039217ec8cf272220e40c4838705f90c2e467883903120e1c135856905fb232c2d28467277a1c9424c87710eea0c2a145c10b0d9509f6145938b005906de22d835f05420bd43ad847506ea0fc418c87630859054e21893ea82230fc430a410b8216129c0a9805d0ad2183413e82fd110606dc1a38111031206d43724153919e190c25388cf0216054c2ce866b068d054e32192430866120c2b4826b060a0622085c8cf02a6042c2a9805d068a12cc2984345919e054c368410b919e054c44184a7119e054c382810b068a1d9c0da877508121db43d48b1c8edb1024253847b278a05ec2b44767894e233c0a987050312042e02e81530f0e042c2b48499014a183413e89fb02f60fbc3e784c30f8a0a84106909d059e0ba484d93a5214d054e57b81528e0b233c3688643a72214c2129c64304d6003412982a10e091b4646780a507de129c2ce856911060d1c368818904d6185439147058eea2e0a379caaf0eda2ab2368c64b119d185623d86148947244430584a28ce71cb43998c588c1705ec0bf8b3a836f06dc3cc458f8af2163a253c6410cca3d549ce925300ba02940c484810a62105c1a385a511061bcc0de8499054208647c5903a86530ca408a86ed0ac2241c43c41118222129a303c77515e5042e0858b7900de058204cc6d924de02622f9c4130505178e17d86ed022a2fc42438ab48b4b494c21d8766839303340e444b98c1e12e2210c621084115ce22c91008a9711d441344c58c5e293a261c553278d0a96152887e892f1bc424b44c1821e1fb2259c4650c910e56316839485fb07b407e4153870e054a04ec387013905c60b88704819b033417e405d83da0172255c63b0ae50486090800c88df13bc2a543d582c212f40b1430b88ae089c65e8c73198e0a84203847706ea1c646d390ab224e10b418584b2878b1c649d341bb83761e321e1c4570542480a1dfc2dd05b63c1218bc93b062d06360e2818c875722ac53b431d88ea0dd431483f50e660c741e285e30b490cde19b92dc86b31cb43998b3485130dd41fa83d484b7097c144825a8237088c3f2811b008e0eba180c3ab014e0de4713831b045e0c02151c16709861ee41514351928229c2086c6ed021903f63208665070e12b407e425b84b6097c97885f2851317cc02788dc84e301ec9a5407180e2026a0a9c78711f603f607e853082131884295810f0212033c237802c81fb233c23184c1013a05443c3818908f619cc3ed87c50fb21f340da859d0c8201741a3815304e206842b485d50c1a03f41a887bf093109c614481cc82a70efc07240fd81c2131204ec6cb013a2bdc467409d905202741388530813b233c0408829013a3d540a8914f0a6215a41a381530c1a0f0c3ec87cd01fa02d407093ed093103f6310863b01fa1e7c93286c7096a00c425584c9218e0fac37c4153a29e02047aa862d0a6215a40728153100212641ac87cb242249ec1a3c7711211054e7aa856908f618b455f80f704aa1f643e683590932203c99140e58eea228204ec09d04e2))) (q (q (ReplayFast.packedGroup 6 0x266110863b0132058c0b080d901ba043c1f880171f52160c10f85bf2712189c2228383109612ac2978557053a1bd49648440853b1b5c14c829d118911062c19389088210c4197473788623662390c091057d12ee01b84ba8a43148402484d28977141441b401989760c62009c01900251c6e00c8840834b00640d2465b8032196a38ac01913311c2e00c88be8e0f00649bd470580324e820d1c01903451c0e00c8dd28de7006456546df80323872368c0191f011b2e00c8d308d8700643d346938032204a335c0191555199e00c89e08c9b0064523464580322eea321c0191835190600c8cb88c5b00645b146298032298a310c01914e515de00c85768aeb00642ba461580323092309c01918a9183e00c8c6e8c1b006463846078032321a2efc0191985176e00c8cc48b4b00645f1458d8032332a148c0190521162e00c8b808af7006456a457380322f0a2b8c019158515be00c8c2c8adb0064624456980322bc22a9c01915dd152e00c8be88a6300645b7452d80322f6a294c01917c1149e00c8b0a8a2b006459f450d80322d92273c01916a9136e00c8b2889b3006450c44c3803215c225cc0191505129e00c8c14894300645d7447f8032324a239c0191761117600c8cba88ab006460e43c580322faa194c01919550b5600c8a6a804b1174012428f851e0b741718ce2851f33dc16d8ddc846f0a3c347910c83af14942e38186837728c4580827f1729060e0548157269905e60a6826f04f62bfa0a8c14d14ca09b41338ad706322d020a6c019029a32440a88c8d0b862b5c0c18b4104ca044c5c9414d8032324464a8151191a044c5c9847f0299044e31a89ed02262354323414d803232440a88c8d0b7632240dd8c7b03062d0430985c315ae05f464a808d081e0f1444487c10f86116422a92110f9a30bc2ef814d046e320c5c980b5096e18cc68a82d503620ca20a8c019037632442ce8151172618e40eb415182a232546418019192205e456b84730e422a6c5a04473803205e456b8c910fb2201c45281bb18f632240c18579096e183c2398b4088db102429644239e9607a21e2c40f0e9d0ca6046840f0d6608343e087c72422212412a850d01ee135c38142d58032057464885c315ae0b5412186fa85ab3254319847f09ce315c39b8739053106ee00c8c910376186c64483c5191a0ca45c993cf05aa11b462b8c950dba176c56b4329803206ec1e28c8d192218dc2f58c75180a186c6448183168211ec0bc8ad702fa099419443c58032170464843298032324430d8c890c0a18c40da869313821d244e341bb803207a4648418380322a6c6484179803232440a88c830b9a006463d8c910b9232242ce8329180a325423f8631044e12dc0dd84d709b613640f480190c1e15e439689a51922187c96e8b410dba1da421188c10a4e14a4403858d0b16060c0bc870b0e2a1e220ddc019192218dc2e48c89096e183c2bc847f0e5a1d743188227134a1684434886d10e21e44403882510921f8446183c50b1a162c29385290ed230bc38587150ea21b7436f87fb0c9a14343238fa3168212e407b8179037623f2236c019192218e42ce846c89331d7c3b0807e85a7458c76d82d32315125603984f2868f00645d8826716c90346068834688e3006458d446f8c3e2aa2236c5cd03af075c32344518eee1eca1fbc77307ee1ddc66643f780321dcc3bb8ccf0eee0fdc3b98b6708a24aa42e48c730512331a228cbb304d204642e48cc687ef1dcc3bb8c4a87e303ac0b143bd877a2dfc3888b82877b1c4c48743479dba3ecc09688f485af00642019330829300642058407185904be0978137029239a200dc319263a03a405985c3003509f67d98135234506560a592ac8037006400d8319032a03a405988cb0b8a4e0c392937b271a23fc1588243014a088416b40d1828a04cc738401b80360c6407480b3032a11b41a3821f0482034413e8359887212721a3c0a50631006e18c80e90166065400d846f0bd22e5c10f80a4868b093484c431d9f5e461c09a90be8633199407485c301650c2e3968c4a8333066452a40e9953603a4224866485fb070c00c92208387006466741998ed6295a074ca9b01d2044600c8e6681d3044407481990cca12149198181803206020ccc11101d21994242923301fb006462340e982220bf407e88cb15ee00640748c3e81fb03f40cc8777061503f600c81c3175e03f454142fda70619920e6c0192661066600c8199038700640e188cb1985070e00c811f03862a0c00c81a304e62eba0e1c01914a630945c083f705fa1ccc0e181cc83330c64235831d068a068c139819917490d1600c81a114f10c7600c83bc863300645eb40e98032294c61280e917010c2e00c8b9114c603a462a42fd80324efc52941119536006417e8111070e167433292d9119624d420a872526f6096c30891830ed6128217eca9b0032354c00c8111273a3242140c72d0f6106263b58b9482232a6c332801911960e1c088872526f61674122938305021cfc0d2825b03110a062ce873f04b646b213ac0191bb50626099813f028a3f347bf81891e29096e00c8dca848b00643b58a84831301b497241119536062408880191a8507361b3847104e633545e7418995360064088847108a22a0c5d7836704e62f3c908882b0929044600c81111536306a088c1111536) (ReplayFast.packedGroup 6 0xec2a986650c1e0ff409180fd06ea070c39782fd060e119400d862d010a120c17d8309074a177c0bb816b02e20cbc3808117092e03b41278183051e16fc39f428fa2aa0ba475f41718216048c01d85530cca03f430781c30e5e0bf400d8085060e18b423282fb06120dd41fe83a50bbe05dc0b5848302e20134158864f0dda34220b8c483088e48b44718327092e0d54152870e82d70bec241846511d20a3c0b58447245a238c7ae8401064d05ae55982b3009a3d1c158865111fe37a4226817102d60e142cd9362851f23a417d848308ca1c046c6811722524d8c3a1417785f6120c232829f065e1c0408b849726c603b41e9824f03060a3c22688731301021607e812305fa006c3168459044a1994232860f03861cbc23c84b306ea199c32186cb06ca1a2c29f881710360bcc17b82f90f9a202c3fb8085053e045c196864101da0f1c15d82671b42459c25088391269021622c837507fa4dcc1c982ef05da1c5c358808502ed0bf607e854b05420dac332860f05fa20cc182862d08ce232c9de87250e0e449a182c0fd0a960dd41fe80bb074a16fc2ef42fd81fa152c150836b0c1e070c39781230b3a03a439f862d225202ec97c8f5c82170bf425c860f0076154c04c854b15ee03f422b837507ea0d3441987330542042c40b87fd10160f0c1c98707119618b418284a1219608cc31586fe860b18b4112860f06ea02642a5848525b61f5421983050c861b2c15d8475273e0d7c6d5410b8c1e1ccc520810b0942190c242861725b50d3601d855309722bdc307834d0e5e070a1a6c0fd0c1e02642a5834d102e202c1e185bf0e0d0d36307810b0dfd0cce2ab81a4817f14bc05f852c807700ec17e413b86fe491c6a0403b827600ec25043098a9602d405e83330d26190201dc60f135603f49ce862d044a4d0c2a581c30076190c47388170916155c419403ba6860f6c4d5860f038611e4259854b01fa0fcc1ba939d0c5a05ec112848503da0694397863d0962097c25c834d03620c2401d43db83da4e74275864b09710f06920869884af162c9ce84da827719940e1860f027612e413681a3274603f209dc2270c1e11dc0d983db01fa0dd41f983fb04ca18b422492530c8610ec0e1813b0782205c47388f90a9504ee31986430c1e06cc23b872f0276207440c87df1186095c1a0876887f7183c39a83db88c6183c0d9847707f60994921862d0386190c0d086330e5e177c47983db103a206441987df1186095c3b480f70dba09721fdc4630c1e06cc92181c30c86352c39783fa8e6b03f49d181c2839b07342b746ff821a190a0e9ce9b03a63f7a1a6c17b01763f7c1a68f308dc31cb43c246df8906139c18d46d582f605f41328b7e82b7056c4118c668d570ef413287130d131c645ad46739fae07d4742417f82f605fc072876b16b5195e0fa8e828c9b19443444407880e103c2b844d989061362185c30b1889045608a815e8c531dac2b446218ed62ea2155c2ab25f2011c0b145f58ca60282273c48709b3308424e43ab830203f211ec61d0a5617d210ac457042a08f205fc0bf0c42030c26c40bf817e02ec273419b860e066c1d54613860e184c3c780bb1689189e887931a8c17320c3b58c84806314bc01880bb1671128e251860b1641179e39285e72562470a2f3c72521aa179c8e146138a5e1e3a306cb430ed62d02300ca1b0ed628722fdcad10be31ddc3db45ed96ae1dac5ac45e7850a21d22f1d2dd03d1164e39281a900ca4ac480a4583a36246e427d8ee48af74e743324557a5421994242846b063503fe36a88bb01fd14c63b583c48a5f02f405f82448a4f0fbc05244eb8c5a09e42a944b38eba1d6c0e144ab8c961992235c5c310721992222c7030c520d8c3264441801a4f848e48ec887e30ef41378874848311a449041698b2a05a2015c3f10fd617b401540dda086037475341c989de13ac2e9419d8b264f9206ec1f11fcd03360ce846901ba09040c781c90199056e41181b3173d0336066815a884b47147b28537236d0fe66578c650e6a32ca066c469019a24f412083df00e63d2a1f8c7eb07e2141427b8efc87e33bcc27f91cc87cf17ac9a743a987ee21d2003c00726410d4e20493c4869303ac4804303860619cc647431b8d9e4f2218bce4b11390c060be8424851705ec13c828b1bfd0b5e1bc830112290916586876b161d08e629882670a4d08563e887cf0ffe203418b41d39f62484a0e5c61d18f1066e45580bb16b1065e22280a70751055612284b88293402486481fb1db5046e32b811b1d4e07f4741411b83fe08047f3411788ca34ca02cc11700b20fe43b9860c80b31b7c08b82d711ae0fbc0d1821506f2016208bc19b07de15ec314814903460ff43098379022e09dc02cc0e9032e11ac5e58bf524ba487c05980590dfe17a42f381d302aa16e40398222822f0de411c85fb0396486c8a892a10c022a742f8811706a61aac1a48d0d0636046a10ad09f1011066e0f686de831719e433f86fa806b11a42268949006a036439b41598132062c0cd819715ee09dc109839a81331994052809902b2178c33284b3126a351412d8215072b183c3b5860c842b0e0c10a86e08707128414ec76b08e508561ca8705037a04441f782b507ce418440e82150fbe2ef40b041d1a7ae4c220e3d1fb1ef214dc8f040998132074410a81c707e1)) (q (ReplayFast.packedGroup 6 0x28aa1d2c26709c100a6014827f074913de59d8af904e6285a27ac875077a09cc95844eb88ba111c8ec44e38c6e157a270c27f17191376600836514c1136e3268242886346748bb82c522810d662188358898745c48ca82c5227112e627a8576896f13d42ba44b389ea4a62258c4f509c5129e27a84e0894713d426e449b89ea130a012c5070049022e0458024892f15ac012448b8a0a009223dc503004911e6280802488eb13fc012445d89fa0092226c4fb0049111e27c8024886713dc012442b8a12009215ec6b30049089611282bc833722ac0cd400189fa0002205c26509350bce1798910871314741c440ff8c7603fa200c503113d0c5e1a5831687ff07b449742d788260b5a11bc6af046d05a610981688033048c00c431982460c621fec14d14c9065e21b819687f719e429043f588b623321f9c7730eee32f21edc77717650f1e132817b03661b942ec92c287870f0c7e1812d1e090f0e0a38e6c84d3285c1348a60878328741348a66874b2e2c1338b38872700ac2e085bb09990d7603a835c835f05540ac9233035d0e2600985c9221d02260448024870f2bdc33243858ed6117218ec16102a904be097831c86ff04dc72f419b83362f7a1a9c02b0ab61be21a6ce791cfe04dc72e4333881a24e20bbc025125e107c0518176849f2a241278a2504ca2842196c06f0be90ca600a801d01410c2635686a100550c1e0bb802481cb0394596405f8cfe4a72000c4c30e2a2154000805e860b0f143b5854a85fb0dac2a542fb84f2068c07e827903460602145c2450ae6152c145866a85e707b425142ef82f605f45e042eda02a436c0fd8eea85ab1c443898c428583062c26a42b185021792152c9fb02f6357a04cc09900090a3e1478a870ee62992147c76b0eee299a0dec40f08160ff456441778b0630d477084ff235d02360468024805714940158024827712dc012c5fb027600941c49393054a0c1c48c82790c960b5209dc0250712192c09d802505824e4c152802505e609e4982413b804a0e24242830725420c6a012d311004a27cc012813b27260a940de8c9b0f5605da0dec02502764e4c1528567037a4d0c15841bd8c9600920bbd34317a5049e0bd8352804b0c2409d931127260a940bb84590f16488c0bd8409194208d405a828f004a2f4c23281bd181a120c17d922d024e0cb414f832706e60e4c40887c90b760ca20dec30902764e4c15281770f16488c650840902f61e540de9310851f0c2409d9393054a05dc3c59223194210240bd8795262217c417781bd88f616ec9e28ca482ef05dc09d9311060e4e4c15288a5037905de183828f15c20a3c0bb813b27260a941768cac851f0c1c9aa879502ee453c1478d4b0fb61f1405283ef0ed60cca176c7a5194505de8a782ed02ed04ee17e813b060a4c42199d393054a2e6c65081b31d8504ee199830902764e4c15282fd173a32b461c8ca308c2453c24d828e85fb0ccc184813b0f9648443b58c371736453c17e433386121f3c3e293110c72191c30d931127f606c41839393054a174c95085b5051e00141ff872f040e05f46514329a6220c1c9c982a515be32943f781b1036a4fec5cd42ed8b764c4209dd31105da16ec09d4309a6220bce18382f8827704ec17942eda6220e1c183939303520bb417987250e263fa2179d311070e0c1c9c982f305da06a439286611fd10bce9889393054a1f3c3e287cb24220c1c56f817b08120bcc71d93fa85e732b45cd830715be4c4416382f2860f4c440528415061205dc18383888613170c9884307890a18e4697413b8ed604ea182c5bb02750bf66a5828e85f34ffc00942f785ee1d143a8903285ef40c43a5903885e716ec65242ef981a31ec26c8a6c85db05d491a851a840b05f41028cf882770bbc17682a5194e0bcc57082c105ee30e40bd840902762e740da8a5d195904ee1798ae105ee30e420482ed054a05ec160832927f604ec65642f78582453c0bb42c185e60ca41c482c126f90bce17782f707120bca17bc329273a12141528cad264627cc5ea85c924663274651935d18710bce9c8817685db0bb41c4939d05df17c463e42ed82ee0ca430f8ca7076a17c463e939d172e0e245ce817527062b841768a6f194e2b845ce81b502ea0e24051840f010e4f14743847b25d601f403d8ea10aaa3a62176c4e7181e103c9e142b3971e099459e42b18c2619ba152c2a516990a9e7218598854b1dac5a7428f98c21dac631424f84de09ec50341bd8462146c6ff8c3682ef1cfc00286d30e5a1ccc63141598346055204cc099028a051c8d240999dbe052c785401b803602640aa401b8246006c2328649268605640b2834682b3048c9a184650c92056200dcaf7003505c6199815982b20594286415982b205ae0b2847282b305641ca41658ed600ea0acc155034600ec3b581810dfa163430c8713078215a443085bf0bb504ee0d88a5c822f1b5c153871f1f1d00d62318164802f005c01a410b8c86152c316864106be0a8421540fb856a04ea05fc4a706c21692042c123017d00ee307803b0aa6042c09183fd0cca021432d8417177e070c32186cb0e5e0d9408b80fb0c224e34990885d094241dc0de883281f7183c0e1872f0c86048c32d841707fa1b1439f8839094203ec1338fad0c5a442436092e117e9045e20b8bbf02b22ddc6d040858216) (ReplayFast.packedGroup 6 0x1dac0a8409f95ea0d6c5bd4019808a00242498319013e172407c8123057a170c05981450032042408f8369037629a439693d7249e4c24788411f8012124c04f813304ce0ddc597836b0826091444a8282821300242498319013e04cc08f836b0211047e00484930632048c0dd876b172504261338377048a2cbc23482d6813f048c510826700b70d9458940458032027c2e180450116016c74e841300e1016e17382cd05b23a9474c91251d2d011604f85c9008a0064084805a813f011400c812302b2016c1b7856f0e26047a02dc08b1d510116091804502b21c9409185bf0166011422286ed0246056433e80050e5a016a022c1230b86172400c8045146a01c439283790826389c9eb930909e618dc376802b1062189a022c5c90e4a170c2e480190012048c234804527ae4c24038837908260a9c6708c31079200aa022c5c30b924f5c02282190426065c2f98070808b170c03885f30bfa1d7c39d40198246087410b82210cca17242e18319003204d409e93d702ce011404f87d700e62f3445180ec82cf048c51a80710fca17f209ec123075e0e7c5e68123075e173c192891500e104d600c81230cca170c05983190b92088410b821d001204cc09f814b01f204f41d781351e2e4b442e78325122a1cfc129413d82460af40a5813f027a1f5c02193d726123dba09ec2bd029604cc9eb93091f85006633283190b9208740048019026604fc0a5872501f2048c09a84f51f8d04d63eb80430092086a00cc6650b92048c3928109026a3e543eb8043003104d609b90f882130dbc43a40f982460e9427b40ad8c6e1ca405692b88033065400c409b83820d4200ccf3d21f100260918261013618e495480190b9a170c004936d27f6097c217843b146a1f5c1cf8d748193048c1b784dc803303e404d92a90c72006413085c31a5e121406440f981360294954801904c211ac064c73f0192016404c40c98e7e1c8c00283670605026e130809b00361c0a04dc26101360d84088409b84c20d9432240718e7e00141b7830280cf1ccc39682d518e5016e1b7847e80b30c0c13f805c806f129c95584b68007000c7578071031a0034084912100b23e6c098805b0e164474288911b006e019c25b88590f421ef48248341011d019e0848e1880b30164033911c80b3042489080031c32003c0388d050d1a3abc0c680590b9a003403087150a66129c00984c5107d019e00181091c323abc038818d00b2173400691210a221ef488d9049006e019c299928326ee126a001c1092242063428c911d00b21704001851f22361734006851300023d0a038d11902121d5c89040678682004a02cc18d00b2447428c8eaf001a042470c80671f3604c418e4067801e1be202cc0c92236003408484d70056019c00180711e86010c28981570442087488c805900364c2c79092f080e3042489080018a6e0002033c18d0b8a16f42ce80c90212135c01591210d1e446c006813d1f36019c4868a0d107a21147a187f3008601c4883838f052a055404d8fb1026a068c03781ab080e41247f79119007e059c20d8781076a03e415b438f8192042426b802b22360034890813d071e3e6a038d12100e20e3e091870a827b06342e2859d0212448434785131e8622b44179297094503260c6851f0a2244740849121019204f41c78109001e38621c7ceaf001a3e6c098870a827b063428f8eaf0a224474030810922421a3c2ce84b1107e215c2de800d0dea12dc2a3813d1e8503261c7818d0a3e3abc28881090ba203242ca80130a0a3fba1c7c18d0a3e3abc288911d00c20424890868f001a07b47a7821f213a3fbc0a3803308090d4643c83e8831b0424890818d1d5e10ac006434183ea42720c6c1092242063488d93170ea2449a0c6c1092242111c88e81c1225204243a5912082130d0488e83511d5e148c084800d0866446c1fd80490b9216ec001806d014104261a88eaf0a460d0488e88e91b1a0034219911b07f621f40848221087904261a88eaf0a460d0488e800d0866446c9b79107262e449c3748fef10fa0fec2969119075e0e3c2b882170b7e412400183b70c2a4dc40c6810900b114b61a88eaf0a460d0488e852d223610cc006452d83da0d4475785230baa23a46c686248a0b07ec84e443d887a17521a8c3510019131642b8087096d1016047877f0f350d461a0911d08ea147488d8351028e42721a8c4bb06a2448c34a8b9886a311d425b92ab0d990d0634f8517068216c432686b88683145c34f912926121d14893433f8ee62f7a093c265024d0cf69ff8ba086770d0419e833f0676417a19ecf83067a3e221a0d05920d20d047c2430186022922163c2c70a5a1012163c50508e606d416387d90fb61f343c884c506a114fe3b58a748a77004c04680a30a7e14ec77885391de914ee29b853b1e0d14fe009808d014614fc72a85351ca114fe0518013011a3962296c2650c0114963b58a3e8a433c1429c8e5688e728bc3b58a30860329145058a43060228ca202c4fd145e28a45038301143d042e2b4826d08e503f607e84050215095e17d82568a37021c04585cd00251426252816a8a0f1c94754450594ee28fc50e8a4b0d762a1a281c1e90dda225a280c6d918f113fe046888889fb18845d344fb8d4a398222ac58d08e611549e6856889f3170c1fb44e184ce0a3a134c3a504d2)))) (q (q (q (ReplayFast.packedGroup 6 0x9b40d284ef0c760fcc2de820d0f822054217872b0eaa0e52217c12306ba16e48268c30884f1c943118597172d10862528664881719949ce850880ab048c02a44078cca0fcc02288cb0e0e1c941108edc87e7048c1f980e9010e0352202c03b081206021f9c08b0b8a2a6c04380ce852330c4068826d0779027e04f8e8885131d143a5909284630fcc30540818d72090c04040db8ed608c41fd82890522101424293430d9e0e3c03292b101b510163b582890522004c2308a3114b6102c53e4291802605542028a3104ca16ec2f281b502aa296c5b587db0b8e1f141484405a6fe0552144c155014a105c2e185c90bca296c52b828914f90fee29f8a768793013c0b1438f8a4a28f215dc88727f50a2e23b8bb684af29d450d80c31479092e2e185c90e7e0ac495887251f9905661278012810b12ac0aa8665273a04fc1fd909f0cca1954255815902aa0214125866b05760dac001424b895605640428665080e4e7409f81550496095c0ca8459071e000c038878b0f9e203496340858cca4e74255815507924be48998551002602141458195131d0e3e15d838f04ae1dac150854a87f709e484f80d48793427c95085d085f3173417c43c59c32198c44643a582c2151c1a9438789724ddc259410b953601561c3810b02b205541708a99002609b48a780548217056417081550d822a648a7803b0ed6042a15dc571054219aa010ca1300420aea1b0c11b1dd212f40fa9074863b0c741b043979dc207ec80742e185c215ea1c7c3c5054215b207dca4914b22a1c07d8a7a832b065409f438b81da4d8c0f1437f8c3a2b021b7c54509950db62048b2086a30d44870436786ce464a1b0c36123ad0da60fa90c484d309a427b43679dae11348cd4361a3d2113478343519d4611348754341a11a43dc0fa8f06867f3a7c23a90de864b0cfc5e4431d863a10cc23a8ef4863b473c2458efe8633130c219843085fb029c4358b370a1e00aa17dc1571f6d0bce2ad802a85670d4c0b0426f856609bc13d8afa85df3a7c23d8ea485cf394c29c8efe85af3a0422e8e7c85ab0b5c16a848b08f63b9a16bd1b11dca00948e042d59dc210ac8d942b78916438a065c61f01950a462078290824f09940da8631024e05ec20487ef08da109c3e18745072d0a46046820a8017093400587e3052103e607c91eb1e1211348ec42a78e4a47f41de821ba1ee3f14126821a853747dc2458f0c852b11ec0128f06850715e409d87110e8109fe3448b2a81f303e48e884751ded03e624580f884ef0bcc0d488752029098e23c8ea281bb037413181fb03de3a42131c6571fa904260848ea282fb31040be8b2a84a73bd40fd90e484730bbc122421ba3d24fc484642138a423c320bcc179040b1ddc3b581db968609945ca41af8ab6225a0cbc34b1172058a08cc119032e438c21990ec832f11ec22e90de832b05ec17d414f8c9605520a2d1c12362111c8dc413f8a1a1dac31640d181a223d208cd0eb21c2111c87a40e78afe43d206ac2f9019f15a43b58552819318740b0816300ea033c31b852b045a4e5a05fd2650f3e4a740b140bd85f215a2038c03b0caa0bf202dc7070f4501569ce816a80130dbc3818071024628d421f805b0012065c31c805509120d940438c05017e2ffc05e8e0f0fa21f3c3da87c501aa02cc07380c90232053c07b82630362250a08cc7030b8e125a073c461091208140d880e704c5035635e80f7029e170424b40bf8e0601c40918a35087e016c1b28c0508c200240cb808700aa02fc059840f0b76222406440bf824628d43818071087e016c1b28c0508c200240cb80870c72015424480bf04c6039c06a80c881cf1184444858f07de362c5f740d58e0618e40918a350b3a1b641158726817f048c51a86d90012065c02a80710362076c0ea82050192039c210836d0152035202ac00900e2048c1308703146a10fc02a805b04f20652038c66500e206bc0de841d027e052c0a28f5f0a2602fa038c1190b8201c20e6c38b205506be02285cd0231065e1b7819586ca2ac20c6cb3b02762ce208cc18d0232006420e8e2b028b05140a58ee4831b00640de41198246006405140bf9f6a04cc86a409f86fe3a3a022c66506d6006c18240198032173409185c501d20114004827702b2073400c85cd0b96048c2e280e9008a02cc004827706de145408c8606808b048c00c85c501d2172c2e680090036027c05f818d02b204441b08044831b08e41b08470813f00642e685c5024603a40c6809f024600642e280e90012173424181af0036172c1b580458a520114122409f803217342e2801b0e35011608c85728033006404f8045031a11241b28110831b006c004836b0471011600c80450149059e0918170808b027c0b385bf02460564110808b0089059e04f801902ce10540d24167814a00620a8c56d0e26070a04fc019014a048c2e180e9013e00642e48221082e10540a88935000a022c39280671d51054609180b281d303a4059409f80320a6c0a58133028a002404f8ce11cd61bec75b8352813f17247358503013d04f69918465087623c204fc123221245846708cf5013e48c209acef908663c0a08fd1db23da11347854109a1ea009487040f99e0210cc784409f8c3a1402022c7070a0d00663328045092604fc00481230b92170c18c80b301f2006404f82671686) (ReplayFast.packedGroup 6 0x12e49bb8c028223044416d82c51d990bd6198814306260c92178c537232d0aee1e08a30805309a40c6813b0051006e15d801a8497092c00d42b586fe006a0e5c1cb0035032e065801a8557108c00d42a185f2006a14fc4f900350a7628d801a815b02b400d4297867a006a145c4e300350326064801a850f0e2400d427d9126006a13ac8b30035096e1c9801a84ab4ae400d423d847a006a124c5e3003508d6613801a84530f9c00d422788de006a089c1130035075e0eb801a844b1eec00d420d861e006a101c565003507a64f9801a83c325b400d41d3a46a006a0e1c99d003506de9be801a836720d400d41a5a56a006a0d1d25500350686933801a833f494400d41958c6a006a0c8c5bb0035063e2e4801a8303171c00d417b8b86006a0b8c5c1003505ae31b801a82cf186c00d41658b9a006a0aac63900350546323801a829f187c00d41018c3a006a05fc01b01de02fc933810102ae4c544ce4101803618749328157114502fe00d861d0c6e053c451815702021d9405f414f803618dc0398429052e1d9209fd3ff0035009609f80251e1611ec7884025804a122c8fd413fa3c23be421591da8257117423c8f0a824f229400d4117a6a2006a086c01b246a104403240ef87ca006a071d32b003503360f4801a80df2a6c00d405ba0f6420c223908a808b058c0708d0680774f440b0402f80720d54705401b805e00ec02281550cca006c57b80e300de03bc02d406f88c6248a02dc0e3003601140aa805b019a04fa02dc02f007601bc376827501c60e5402d816b008a0554332801b15ee18a40d98461021a049c1f781170e3a1cac4798817103a1f343ef87c90ace02d4105828b01060ee208bc6eb05320dc437d86b7022e0234101410d872a016c0b581b302ca11f42ed40e3805e00ec298866500362bdc231839500de1bcc07192cd04ea4cbc15a835f22b5038e017803b0a6201140aa866500362bdc1ca806f0dba038c2568275265e0a1c15a835f100642bc45880ef127e3d541c240e3805e00ec298804502aa199400d8af701c60e8407e940501de03f425681630bba3df404c40fd818e341c37d40e38e1200bc1ca805b02d600ec02281550cca006c57b8629036601bc07180fd027e494c2248d5504ea4cbc0c782b502a241646d2816081fb1c24017866500362bdc379839500b605ac01d86290366118c13280fd06e60ec40ba8a5c81fb00bc01d845f00b605ac3828227072a01bc36e875b01fa09d414382f50b6d03f6022810d02a9038e017803b008a05541af810d04e9006e017805b02d61c1411383950cca00ec022815507560dd4071813f0c320f1c31480a500360fbc29882ab0542000c38980fc82233aec167911281fb116c3ad842d061a0fd2071c3ab005e016c0b58227072a199401d84490222038c00d81b70a61038e01780fc80df00bc1ca805b02d600ec07186290366199402281550df21abc37b80fd08c6049c18d84ad087609d48ff814f02be05841d6833b018e01bc07781e124be059c095414f8cca0c6c21d862901fa1bcc1ca805b02d61b1c07b8151029e1c241d18167027e03bc23086190f260a2a0b3c04502aa3d540d0839d251905461ca862901fa01140aa8665095a09d415a831b0876016c0b581b30742226482c903d06be03bc1ce8304829f01140aa84ad04ea0ad43148d55053e031ca02816301de020c14582f10fea1f6a093c0a50cc903f69e4866481c700bc02d816b0e0a089c1ca8665008a055437b86c70df200ec3ad8af7014a006c1d582210a6205840b1845b06ea49fc05a81b7054204441f0848306ad00be332914f0cca12049299391005e038c077c629027e016c132829c81c701140aa8665272200bc314848124a604fc1d584e700b61e2c3e5921101c61dac22a40e3805e0114332815509ce044407183050902494c09f805b0da20eac1128385272218a43c587cf101a1f2c0bd80ef01fa05441cc40fd8c7648440228155136e16040a7402f8cca01140aa848124a604fc1d580e3060a115c9c8805b09ce044436884a10386154c0938265106603f431d813f00b60114250855304ca18cc0aa802f0f9648442c08255029f175c07b84e50fce112c264402f808a0554260852b0c76016c250826502f627ec11a92230c0a02d42ef802f0a9e15f407f40ef80b60e0a071c6550cc9014603b8050819f1bec0b0816306a6151c2e58eb681331bec2ff8f132529021643d80110d21016e02d866480e34584024c0490791016e022814e80ab4c9c96486fa808b1994022805b024601549c8817080b7199402d86550109016e02d866500e20dac2984085808a01540b3405b80aa033c0ca80450346048c04381d2808b199402a813f04f2033c022805b010a20e412d873f013101163328055027e09e4067804500b6021441c8485069e096c39f80432521016e02a8665027e0d1c13c80cf2722059202ac66502464e7423383f300aa038c02288cb080e1c1c392805b259a09f476e91a300da05049728f5a81c719942338b1501c6033c205826d0cca08a409181a50c7606046cb819101de13bc3cb419188ce06446cb81230492219461885bd1b250606067840b04da015420287070e4a0832071c0cf081609b402a8665084200ec20281a50302038c213819f0e0e083620d90da833f19946cb819f108619943118b9702ea)) (q (ReplayFast.packedGroup 6 0x3b8c02882d91d69014609d8165086605fc0bd818f035612d4005816d014a122c7508ee3091a32040b18161015233b4026810704463a3410888c7076e0144763421182ca10cc0bf817b031e06ac09d800b02c2058c05484b502da02942458ea11dc61234640804d020e0dfc040410798fe03dc03a83a7005a2e2c0e28377118d002e110821700163594832907105b20b3482788ed20b5002e0b28221014a08740c7817b03da086c33b8b4b042209340058fe321e20a8c869400b82ca08840528095042e0874048818f02f6136c0f6812307d2054c9d280e30672121c1fb83a900161bbc0838fc0849b308c4638c6508061c648de4211876a213c66c82108437059435c869b0ded084610883bb076e45e2108c74722d504ee0b2817b031e05fc0d584330a6a14dc09d801d21de3dac10b8157210e4cdc7df824d09f906ae13992cb262a1bd20bfc13f02ca11ec219817b02fe14dc0d5809103ee06341148f6903ff055c12a41f791164c5437c41ab82ca12d40bd8161035609cc1a941ab896a0634015417f82f612d40b2817f02c20d4c139816d02c60594219848b0cea031c35c8eb50d420b14763417f844205fa0c6c6f1049105fe0528230816b058405a8f9d005502d60b2801d0a6a0a7c245843302c602d40bd8273045209d40c680a502fe087c73e418d831a320463f835b185105fe39288d901f105f60a7815082eb05d4219848b1dc505d67708475235d05b60b6843309163b520b6ced308ea46420a5c061007d0526091918d236a470c8e391bd08021b0c17d8f62827b3b941338ea2818b05840d481ab02da03140a781a505f9045e08b8fd103f640fa08bc1f103ea3f7a01fc03f010b147437d403f854205840b18117007e02140b8818102ca048c09e84bb0292029406090d103ea0e5c837804b017105260b08163083e106c24086f70df608a4991849d001e4b5413a81ad029207ec1824149859e3fea09ec16102c61bdc37d800f25aa009a096c12d202208047f2412d83f607fc86a4117810a06040b2812302c6058415081170dbe029439286fb0452106c96a93d10a3a04f413a8481093a494c0d681491e1204b477b41498246009c3b1812d1cf604c60bf817c825b14d417c83dd1ced046e1828e970a6a0be208bc18102ca023c08b803f05420604392811b10ea10342498e9c82373aa417681fd1d09045e0b2841e807f06040b2808f010a048c01f8e79200a12ec80185110a3a401c1718003022e075a01fc08502ca048c37d851d007e046c25d80d503f6431208dc0d503f6430201fc1231dae3b4c29a866d007e0e1a08bc75910d500ce0918517006502160c08165010a023e03781a8810b0a840308163010a018404781d304521bec0b0851d027a02a413a80f2811f01840b2841f02350216030817102ca4fcc32980dc80d705940b1816121b20d8406a40618a461bea022c06b006d00ce0428117008a00cc299806105420072030c79d249a00740fd851d04a6300c854403380c200cc0ba801d025a023a08bc175022e004c096c1fb0292037408d82cf214a42da08bc1650039021677f801d02ca03540fd90ee803b021400e831d024e443c8b0804f022d021600e80851dfe3c1c22e8f0c810b0214215847523dd02168fb847923d10076042801d052a0a6a042c01d096a072c0668167010a3c1c753812d02963b6a096cea7003a1564748812d1cde156c37b412d81ee093499b84fd027605841fd4085803a03340b3814f096a072c34f84d7091615641a090f7002605ec0c982731f8a4cdc10d812d054e281c1478a2f229e036a02bc231092e0a3a00ec057073a021400e81cb0a5605ac08087650b5a0842042ce391c1a19e41f5401d810a0e748ee855903ee03341d591d7073a47740c98fbb026221ec008801d0ab241fc302814f02ce43941cd8273049a28bc1fd85e509fa281c230828283ef05ec1cc8012810b22bc1dc8879010a07da1dcc3ab073a13b49f88191228a0e8c887902f03e242421d5c39d1dea3c3433c83ab099a1344008819110f50eae33c8cfb00ae045c11e804f0b22134a1cec39d1dea0eac2d983b9228a03741d143b9875616a467d805704790eae67d86af00ae0eac43c88af03ed0e761ce808d075b04fc1d143ab8422164411e4211822e08f402784d30ca2193c10885848747004c0c7817b0b4d0e7621591d6873341fc87281f51de90e5628f88b8872705041fd438d871a117423d9018871b408c219901c85af0b5c73f438988ba474a1c2c751207207bc84c412b82563c0c21591ec823f047c09ac135091611d48e9433d867a467a1c1c47908ba39fa1bfce430cf600aa188ced51dfe0c4475a4375883e0fb420e437388a2323c3b5814c86e3059c080834a86d71d8c0a6426f80de09ba133c1fd1cfd075624481d50a7901660748059213e099a1aac35500b24794902847b24010d561aa90e686770cec1b5847b086647c21b5d1d108ba477a1abd193232a11748c84355a1f211ec87e42bb857640a21a7c45d20f90d1e0fd81ef1d250cf68cd844723250cee8fc84eb23d50c3e8f691fb088e476a186c669235d0aee8108447203509ce445819302c1093e12789c884cf1cb40dd405980b20ac20ddc2bb037609cc1338b42839b0e340e641338a6604cc7b383310a5d04ce8c981831f7204cc87043059d3e42c416490a085f3) (ReplayFast.packedGroup 6 0x294059821d02ca063c09f8395005200b49eb87e5092a074408c8059061d00b61d78081073e0952014c18f027e0e540bd800b04420294059821701d20594392802900aa026c44583550ea6019c8e24029831e1c9409f839504520884052817b001603a40b281c10e7e09541248051213e060c37888eb06620484016838f064a1244014813280ab02449d6400b82ca05ec0458081031e02fc0cb8221014a002c02a80cf00a2136c04891c30e8a4712048c7530e9a4802028c0510ea60cea02ac165031e02fc0cb808b0442029404a8091043a002c0bd872500aa041c00680d30e4a136c08f91c50ea6480208fc725023e0c2c8e1877710e9047e3a482d92345041e05281f70e4a046408380510676123443a40cf842e08840058165031e05ec9eb81d1092a1f9408c810700a20c3c24683030bfa1c841f440bf811602440b2817b017d022e09f8165031e05ec0cb80cf04e605d40dc8165031e065c0bd80cf04e605b400587530e8a0c1c08f821f1952022c00682db07223a8c77884930b1230ac9c88946837305ec0b2818f032e033c13981a308261d144a3811e834700ac183875302eb074407c4169829e08d202dc05b03de099a0a2c17508ea10ac8764139877e3b5c171919e821304240e782ee825743ac13190f4816f12bc81f407b8a5605ac0dc820280b7016c05b807b20f1040611481fe81a707349fc40bd8912075412f40b788f610cc842408d890a0792045d01b1cfe1134810407b869e016a029c3bd0d5609945938711165501060a28041237210ac8dd404188f211d48e04035824e010c03d80b7032a077c0ec8053006a053c07782250082068a01ac08b0086226c05b812700f604542d981df03b2014c08081dd02f6390c01a86fb114e3adc37c817f025100d603282bd006a093c752408b8086226c05b85b3024e01ec0ef81d900a604040bd81151c86023404580bd01a6019401a821a81a7074c501877713f9014e8a28169037e014c1ef80d303cd040616b8139204611d481440b7824e174c08081270086045444d8219016613ec72180a5027e1334326812b00b24bea020c04f0a82134c05b86510081079e45382b4827b04b409e4101824e010c0808248838705ac2ae413985ae0e0c21590208203244c8a685a70272070c89b810101de143a095c12b23f63c4423a91f280f7010c093807b046a150c37d407b83ce08a403d41e78086226c0938101099e133400881e70c9e08649a5884c80f707cc021812700f6079c468407b808603bc10c889b024e390c15682df00f64d2c32c864f226e134c301815503d507ce08a80431136049c7218371009e0d2c3fc854109a61944327913701de07cc0fe935b02aa079410c827105bd07f609384d31136390c11580b703ca01ec10c82de83e7049c2698e4302f616bc2218435097e02dc1d8807b08361c3208ac0431136049c0b180b5809e134c3289137069605840778075016e08f2023c541032a0584077807506dd010e1268253042e4c340218917042e09ac986804704a6010c107832d0b6616ac13381070026045408c81fd03e602d41d9805084d7085c9868043034107ce15c8d5d03e502d605a831908f6117489a4267871a0aea129d277049b049c01585b309e200ac2d988791c15088e07c811f0ec61b8210dc77313f90846037824e83b728741328a30839f042421582b6838b107c0608e9c835711740a08e5282ff1bb488441759d4a117475041459dca3b8c22e8ee680a301440a2416d82da0d9a083c1070679054e0b0815f00e624c209dc72d03b504d619f843309163a8206bc6d701ad041e1ab843308f6467205ac2dd0631028635f86da810301cc0fb4051820e10cc23d91ba807302848f18043005b153417a400b82ca05ec0c7800b00a200b401c8071014a020410e884f128e02d42478302816b01c48db80b52332123400240b5814a02d434e9175059a466205ac6b9261219ec5a580b4810301440b2817b007209cc0c78071005a05d43a6873f026900e60168051031e059406780910102390c94e864f269600e2040c0cf012205ec0b281f700a20294016800b02f605941ab811901021cfc181838923c100b6016805102f60594067821d042e026c06685e90bd61eb41458342820f46cc22e91ae81030c34246845d236500b602880a50016063c0bd816500e200b410e8217010219dc5a5867b016a0a7c07184db02a502d643a913b236a0b648cb402d82ca05ec139818f00e20144005816d02ea00b4040837f016900b60c7816500e2002c0bd827302da01440ba816302c202a40e781c5005a013405ac2e505b23aca028c1650442063c09f819702f6033c139816d00160cfc05a81070826124c09d86750486014209dc01d03a20dac07c4107816a063c0b2813f032e0884005817b04e609ac19f816d01f2124c43a40b5831e059409f8197044205840bd8417082a0d4c139826b01f2041c33a82430169041e0b0835304e61bdc34d86b919b202d63a2813480a30c0c09a400b896a05fc0e5817f0df604ec0b2817b031e05fc0d5848b086612d4005816300a2087c73e8211020e105c0e980b4842312d40268ca912664b5409a80f9082616241fc410780a2087c0b2843302fe05ec0c781ab0276002c24584b506220c940d280b503a23e3a028c13b02ca10cc0bf817b035612d4005816d0916))) (q (q (ReplayFast.packedGroup 6 0x1d6021823100ea4d0c24286cf212e002c9ce81810352004c1ee87250a3a02943d790a50002009c20c807d014e39d473d8e7704f20be2053c04300ea060411884850d9e1c9400080a50f5e42949a1909708320f64005939d0352004c1ee87450b0e403203ac043000208c4005807507f61b7c0b0851727a201bc05340b7a0da161c74a40a7846200040b080f7014a0fbc0218171024e002c0098019016a029c13285ec816b211c65a40a78016004c0da82510fb61f14103820b07ba453c39f81e5000a241405b4075800208c409180750086000411880a7016a060405292d3030a1d1406840b58462002c0008129008605c409181d30716004c0598019036a0a7404f40a78462010c00081710016004c39f82c3229e060414840018002010c048c5190555000602182310016004c04880a5024e055c04b81710a4606cc37d80a1015e029c05c81a90f5e453c00040af8e4a127c94684630d0a1b3a053c1710016004c17b83dd08c6453c96d81e50003056c14480012129028639f865500b10246021818100da002c3f882310122452c05240918462002c92d80430df205fc3d7848502e24ec436787250462002c00981d307ba1be40bf801b05ed01d604d8ce080870244021800b00ea027609385d3046a06bc0a940758086002c00983fb014601d437c86fb06a61bb4094888f0117031c47040758016028c1fd806f00861a7c04584f3032601d2045c0430d3e022c2ad85f70ded026e03780f1263a33d2045c19100861a7c005801307f60224051806f025203c40d3834d07ba074435c86750cf63e3a021c2310116049c00585d302d208a411a82470026192c1248f4b00461bac02186f12612026c016801d01f21d8c5ab8265052d026e118800b0026022c09382470ba608d47a582290046010c12486eb0d7219ec98486f10dbe17a405283b30c9618140b4819507de020c9ba8821013616e40d89301229e12041ee849d012a0824227807d00a6460204dc2310116049c00585d3046a3d2c12486eb0026091c114802300861ae41948349015e20840ab80830cf64c2437886df0bd202941d9864b0c0a17bc0b480ef07de23fc8a783cd07ba113c04a807d00a60a9427f8313178102567fc9001206a409480f81032055010e1a980430232208402d408b811602460938246811708c404086ed0dd6002c05183fb005605b43789309003a03e43b18365182102060b5800b0df21bdc2b081c325ba049c33a85f9014206dc2e9824306ba4c74058407581da04a2018c07503361dbc018407d84fe1c4c31f407584ae01d429780bb16ad01d612b852f17b901ae085815880cf1bc428e85230a9212ec03582e505a5017e29181630a3a1074019805f0592000c3988d07022e0f4432e405fa2ba14d48b140338a3a148c16d82cf00be14d401981110e623ffa02fd0b1221607ec3988ffa8047043c12a4001a11e008c74a851f0a324204844805f00023caa02fc0231d2a0594289402385d241b200bc01702ca063c05a4017802e05c40c88b690045005e00b80478a8e060475b402382e206440234017824e005c02785d300461a0c263805f097a058202fc1e5044e090407993e924d5005e027822b02aa05840548075097a12a44a980cb002e05bc9ad80f3033a3e3a011c1e506f2194c0c084d501be03d40648017886e017a003c12702c607b42e98653000e075c07082ae800f07b42e980a703ca194c288807d0dc618240658023039603cc6ce8469063e005c00383d11c15017e3f483b0808f174c2d9802b008e0d2a02ec6fb074a058a028c05d00a201e400580c102c6019c0c087250296017c28c83f10a46052203cc00b12890176150805100ba0ccc142826d08122dea02ec18100a2019c39284f50bce3d8c0a0828e80a3019c005818105420174170872500f20ccc13c828500a101e63928277050a164a02ec15503021c94150817100ce002c0b1809704c20b840af80c10352041413b811d04f61cfc02e918f202e0d8c58b809d1621019e005841e80b30aa432f873a80ab3ccc86b90d508024342028c36d04ed00a63b983da80332e8c3b58ba0801700a40bd800b01d2059400c813f00aa21ec0c980ed02520a3c02a8165003205ec0148193001603a409f887b01da04a42ac9337016601440c79391014a105c49a84730502092c0e892b1068901560bd8165003203340f6813f07460144014800b01d2063c02a9391014a105c49a86f9043e1c9401282f7262a0af402e8745046603b47bb405583da05941d184d702f6002c059802901d2063c02c80250d521cfc279909f00f209a40dd8fa30af218bc3b986dd0dda1684306879109c2230c11f8b72803304fc014816500aa063400e81ed050e05b400c817b001602cc0c781a3051e4e4449a81d1044501560288029001605940c7802b099a392c2d187830696007402a806708ba10ac0d582e707f5019e00e806704260e4c72b4067828e11d41fd85391ed101560c78165005200ac721805102f6002c074800d00aa3c148fc80e71ede4afc18a92b1066a091202ac02902ca015423c87511e1101563a891ea80a300a40bd800b01d205940c781ed00a200b409f910f028a04aa028c3ad021221ec0c9813f021205ac076812507f6050c37882290ac500b609a835080530884052800b02ca00a409f8056805308a40bd800b0442) (ReplayFast.packedGroup 6 0x1bc40a5813f000a058c00a800705264e9400085ef0016004c091805f00cd00ce066814f001604fc009800502f2008c0b0801502c500a6024813f003a0604160401789be0caa006c023003a144428b8352800b007400293f2800f00e40148007001a008c747809f002e3b9400e818102e2002c751816303de39fc0258075011e07bc73f914f074209bc2cf8f0b07ae009a00bc0391dca3a3c00581611d4607bc73f841b0742017493f8026801b0074006800500720f5409e400d803a05c400380170016003429190a50066009c0b1804525a9003600e800500ba00740038017001a00140b1400d801600740b880330302247c14680e30019005e00e822f045a1784678400d803a031c0a5804d0cba0bac055813f01e5001e01e800d0106001c0b1803b0106058c0b0801704b200dc03a804d004d00de005831b0839001e003803d001a00dc01d803f002e002c20e841f01060f440278027059e375c022404f8016107c6dc8027008b1974683403f8106005c07781610192005201dc007010600fc26c803a807f003401e8007214a419c6b3800b083e10741e788630cba03f201bc08302c5005e83382cf20b9001e01b803d001a020c01580070016055417081e902c2058c0248105017a03cc9a1841c800f020c0b1800720ce0ba48454007803a06042a3803f02e2005c3438006807b002c06a800d008a080401e9040808b0034839803d810605840b184bd02590036006803703ea07e486a400d801600341b480d4801b020c16d800d00c600740c082db001a020c01c81f503e2002c7f283a1018900e6150801c806f002c06a402980463bec005816121d6058c06a81f503f6420c25e9020803b008c01e8127005200dc0e880390246058c0b0802d02da03e402286f103c200743b1849307fa4fcc00a4045849200f6014800b0d3e054c851855b0cea1bda014c029056600e609f8127032d00de00581951151008e0148045000a00dc00581270ba606540be8071045200f40898179007201cc01140458052001433a86b90d3e063201ec079006f002c00281270ba608d401b8f4b000a00a401e86f1006e049c00585d303a205a4194927904fa000445c801309b201b40ab93d123c6050c08980451aaa1b3a022c053012a04c436a876b01c900f612480378016001404e4029824e002c00285d302d20ca493c827d1172004c08a86f9009e156c0a940058a3204040678097001614cc0098051000a00dc03a815f01ee024c0658179013e020c01e80a9005100f60b88372806f0014005841d008a0184299851f02e2148c04f812300aa124c06c830308490016028803d008a01840058533002614640c081710a46029426c914f0d9e057c242873f03ca02bc01b80b50e960e14002403782e2002c0f2938102460b4416e82b9046e44348238069006d0146005851f0a46027c091807d083e014402a407d82be025c0309327008a14cc01e851f02e2148c09186f90142003c15c807d05ba0b447a0407d88020b743a5913c808b018400585330026147c0c08097013e219c03e841f083606cc03a8481008a4c8c029928d23460bc47ad407d8a46002c04f851f10ce01842998013007a06040b880970126048c065804501760284057807d017e100494f40bf8ea23d6a05dc00b083a01d40bc4045a18a430429b8f30807b147c29180bf018200f402286fa807b048c8cf8f59232a02ec25c803d05f22154001924d093e12cc33891a6808b03040af85230df2003c28f8229033e0a8405f8519030205c404b80930002034424980d9038e035c05780d30089035e00580d681b30a840b880970246028439f805907fa01d40d2820481af107c20e8373019601d409d40d181a243d2022d3610572048c0228537098501167b48f510d2e0112069c6f901ae4c8c21c820c81a3438c29b8f38819f147c114819f0001030628c8100817f14640808523013e147c8d991c1014a3d8429b8229033e08c205dd19f1eb214dc8ca40b98d461f9205ac68106f502a66b98250814f283c06d8a58813f149c005840f128902360ed826d04f22c0203ec751232d00a60148189029901de06081c5010e164a03ac1550179017609c800c80b706f420e8040809f016c08c402f883e00ba021c4c305964572019c3d1011a107200cc00b115100560528359008603340a7818302ce002c00980a90066118c23281ad0e4a4fa40798015009e013400c805d03c5006606681670e4a053c005801300ee006473a8fdd05923f6a00cc0cd02ce053c0058013047204c41ee86c900320372019c043019a053c0c18167001602a403a80f101e61f4c027804d093a00cc00cc019112d01de02983470ce500ce00584812602004c06e8123019a059c20d8d550df6074403b800101ba009c29a80331cf607bc74540338066045a03bc027060a12ec08d4075819a053c0c18167263a33d408780eb01b2127421d8075008e061c1974075893a10ec06681af019a17a496e802b0de20cbc398867b126605cc41d820c80bb05c42d980f900a600b2021c0cd029e060c054807700864c8c07880f309b2013c18482be808712044fb833680331bc417940018462002c0098043000201d437c86fb00ba0fec043807d02522214063801902e2103c47080b5025e1a9c0da83cb013d0176093805c80fb1be400786fb0016004c47080c719c1)) (q (ReplayFast.packedGroup 5 0xda00ac0050016028c0088007051e00240b64011800a001c005848506364a840598019036e059c367872505c206a400d80a507de05546e780210c0a07a40008013268603c40088ce10a460bdc09880990ed609e40724011800a004c1c78199003a019430080c306b608ec10a4007827e005401180290072119400886f1004a001c285800500de026c02680ac800f00140088007002a008c01c806f00521bc401280330032147405981270016004c93983310136069c076838b057e007c23981b5004e0f8c086872525620252013c0050e7e0ac405b401f810e007c01d802680670014093800b02e20c5c98486b901f219ec4808001034e03b47c782bf2562125c0134025a14619ec4d04011800a049c00a803900de002c00980070df61b5c0088019062e0d4c01985b1004a4c8c0848481011a1cbc3a583c3014d0046002801500721bec36b80230532049c014806f000e002c0b880b3007e00ac02384d5002205fc32982bf025200f201fc17100720054232800b007e2c540f2403f800a00a42ad888f02e202cc011801500721bec14c812700de002c0098007007a022c094403d800a0f4c232801308e606d420783c506420e0407d80db0c0100ee09b83228073005400580070026049c01c806f007a00fc2348029004600ea01fc00500ed00f60378039024e00a4011800b002a001c20f8469007700ec15f85ff000a1bc46d18c31051d00ee002800b002207240768ce102ba0fec26a802b0de2050a01cc00500160842016ce4f1dae14dc769402980521be428b824880531be4011800b0026005400381272612006435c86d7005207242d8802d006f0014147805701123c2c3a28f08805b001400a84651b460972014c00500461be49a3800701020014005801302ee00b4002806a8047001c32786eb0052008c01984ed003100ce12d801880530014375864f000e37f42749109024e1352011c00502d61a7434f855d0ac202c42fc835d0031005600a86eb0cb21be437b86b5055203fc03d4015827e005200ec005004500560028127002a002c009806f003a008e1c7835f06010076002806f01e2001c6704015803a1be400a86f6803b0014003812700de03c4373801d004600640b685b1000200a400a928d004a1d143a591a680530014005853a8047001403780f10016004c0b880b319c20b1a00ec18b099a1b6c042400d883e003200ac16b0cbe19d403f90a31121003600281270e4a0ffc8c68ed1010e4ac2003c005001635fc04880a2800b04fc01480cd00660004011816106a6003400392dd0de2001475385351d3d001600e816b019a17ac63a802302c200a41a9800d25ba) (q (ReplayFast.packedGroup 4 0x225c0a84001800a001c00882e10016003c0b8800d000228d437d800308a6147c0d08005051e0164018801680070014001800d0022000437c86fb146a04fc70c868125cd000e00686f911be001a000c005001a003c0b88007024e0044115800b051e251400480870df6000400980151db236a424483790e960c9c76f83d711c10006002800d26b21bec00086f9000e00441478009001e05c404f812705c208ac0058fb124f2147c8a38ce9005e219c234841d09120de419383b100060ae405c80430a6e005e7ac874b1eb9005604f841f0e4a4ee2009c09f083a1cfc773874b1dd90036002800f0a46147400a80190d6a1adc24c82ff0016004c008828f010e001c0048001045600346d48ed71da600b41be841d0a6a122400b8eda80330014005801300220064043828e8033001400382e101e2004451a802d000100560f48006801f049c00a800f027e443a007c005024e005472180190016028c04f8011006a007402d8041001e0f5c09f80570881003e00280070016028c008805b0d7a027c02081550b72006c2fc800f1b3500760028035000e049c00a8e4300320044005888f0b62006c3864015800a006400580a3013e00440038015006a00ac16a888f0b62006e20e848906e9005600280190016028c00880150b621a7c9848945027e) (ReplayFast.packedGroup 0 0x86ed02d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29455 : (runProg 6 (evenMask 217) (s29455,get4 s29455 0) p29455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h60 h64 h80 h88 h103 h104 h108 h120 h124 h126 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,Z7224,(R u1 Z3 1)⟩,⟨Z582,Z4744,(R Z7815 u104 104),Z582⟩,⟨(R u20 Z1424 20),Z5535,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2326 109),Z6536,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z139,Z3759,Z7360,Z139⟩,⟨Z792,(R Z4893 u127 127),Z792,Z792⟩,⟨(R u93 Z1580 93),Z5719,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6758,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4116 u126 126),(R Z7481 u80 80),(R Z323 u39 39)⟩,⟨(R u93 Z1082 93),(R Z5072 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z6020,Z1828,Z1828⟩,⟨(R u113 Z2933 113),Z6853,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z476,Z4450,Z7625,Z476⟩,⟨(R u93 Z1293 93),Z5242,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),(R Z6328 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3319,Z7039,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7257 u104 104),(R u65 Z27 65)⟩,⟨(R u108 Z611 108),Z4770,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1469 29),Z5588,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2360 109),Z6588,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3825,(R Z7401 u80 80),(R Z191 u84 84)⟩,⟨(R u20 Z894 20),(R Z4936 u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5772 u126 126),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6784 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z347,Z4163,(R Z7506 u88 88),Z347⟩,⟨Z1128,Z5116,Z1128,Z1128⟩,⟨Z1860,(R Z6072 u104 104),Z1860,Z1860⟩,⟨(R (R Z2993 u124 124) u126 126),Z6903,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z504,Z4528,(R (R Z7662 u88 88) u104 104),Z504⟩,⟨Z1347,(R Z5283 u126 126),Z1347,Z1347⟩,⟨(R Z2210 u44 44),Z6378,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3359,Z7086,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3647,(R (R Z7299 u80 80) u104 104),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),Z4815,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5636 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6668,Z2435,Z2435⟩⟩,⟨⟨Z265,Z3882,(R (R Z7424 u80 80) u88 88),Z265⟩,⟨(R Z986 u84 84),Z4984,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1736,(R Z5842 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2714 113),(R Z6806 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z368,Z4219,Z7533,Z368⟩,⟨Z1167,(R Z5146 u126 126),Z1167,Z1167⟩,⟨Z1957,(R Z6186 u88 88),Z1957,Z1957⟩,⟨(R Z3049 u124 124),Z6946,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z536,Z4596,(R Z7706 u104 104),Z536⟩,⟨Z1381,Z5436,Z1381,Z1381⟩,⟨(R u108 Z2273 108),Z6430,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3432,Z7142,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,Z7330,(R u1 Z92 1)⟩,⟨(R Z774 u80 80),Z4852,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5670 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2516 113),(R Z6733 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,(R Z4043 u126 126),(R (R Z7445 u80 80) u104 104),Z289⟩,⟨(R u20 Z1004 20),(R Z5020 u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1788 u39 39),(R Z5982 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2808 u39 39) u56 56),Z6829,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4346,(R Z7572 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1204,(R Z5182 u127 127),Z1204,Z1204⟩,⟨(R (R u103 Z2026 103) u104 104),Z6254,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6986,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,(R Z4701 u126 126),Z7757,Z559⟩,⟨Z1406,Z5489,Z1406,Z1406⟩,⟨(R u45 Z2306 45),(R Z6476 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3467,(R Z7192 u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R Z7233 u88 88),(R u1 Z8 1)⟩,⟨(R Z589 u44 44),Z4753,Z7846,(R Z589 u44 44)⟩,⟨(R u60 Z1429 60),Z5544,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),Z6548,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z159,Z3767,Z7368,Z159⟩,⟨Z796,Z4904,Z796,Z796⟩,⟨(R u93 Z1591 93),(R Z5736 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2575,(R Z6767 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z330 103),Z4123,Z7490,(R u103 Z330 103)⟩,⟨Z1096,Z5096,Z1096,Z1096⟩,⟨Z1837,(R Z6042 u80 80),Z1837,Z1837⟩,⟨Z2946,(R Z6860 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z486,Z4471,(R Z7637 u88 88),Z486⟩,⟨Z1316,Z5258,Z1316,Z1316⟩,⟨Z2156,(R Z6344 u80 80),Z2156,Z2156⟩,⟨Z3325,Z7064,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7266 u104 104),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4775,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1476 29),Z5599,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),(R Z6608 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R Z7406 u80 80),(R u65 Z221 65)⟩,⟨Z929,Z4957,Z929,Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5781 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6790 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,(R Z4183 u126 126),(R Z7510 u88 88),Z356⟩,⟨Z1140,Z5122,Z1140,Z1140⟩,⟨(R u45 Z1880 45),Z6086,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6923,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z508,(R Z4547 u126 126),(R Z7680 u88 88),Z508⟩,⟨Z1354,(R Z5297 u127 127),Z1354,Z1354⟩,⟨(R u108 Z2217 108),(R Z6402 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3382,Z7093,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R Z7308 u88 88),(R u65 Z65 65)⟩,⟨Z722,(R Z4824 u126 126),Z722,Z722⟩,⟨(R u93 Z1497 93),(R Z5646 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z6713,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z273,Z3979,(R (R Z7429 u80 80) u88 88),Z273⟩,⟨(R u20 Z992 20),Z4991,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1755,(R Z5855 u126 126),Z1755,Z1755⟩,⟨Z2754,(R Z6810 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z372,Z4232,(R Z7541 u104 104),Z372⟩,⟨Z1186,Z5151,Z1186,Z1186⟩,⟨(R Z1971 u104 104),Z6198,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z3056 60),Z6950,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z543,(R Z4618 u127 127),Z7725,Z543⟩,⟨Z1385,Z5455,Z1385,Z1385⟩,⟨(R u108 Z2281 108),Z6440,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3437,(R Z7150 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R Z7339 u88 88),(R u1 Z103 1)⟩,⟨Z780,Z4859,Z780,Z780⟩,⟨(R u93 Z1531 93),(R Z5679 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6737,Z2522,Z2522⟩⟩,⟨⟨Z293,Z4062,(R Z7451 u80 80),Z293⟩,⟨(R u20 Z1008 20),(R Z5041 u127 127),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u103 Z1797 103),Z5990,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u120 Z2817 120),Z6834,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,Z7578,(R u65 Z434 65)⟩,⟨(R u20 Z1212 20),Z5211,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2041,Z6270,Z2041,Z2041⟩,⟨Z3237,Z7003,Z3237,Z3237⟩⟩,⟨⟨Z563,(R Z4706 u127 127),(R Z7771 u104 104),Z563⟩,⟨Z1410,(R Z5501 u126 126),Z1410,Z1410⟩,⟨(R u109 Z2314 109),(R Z6486 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3496,(R Z7199 u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R Z7240 u104 104),(R u65 Z19 65)⟩,⟨Z594,Z4757,Z594,Z594⟩,⟨Z1440,(R Z5557 u126 126),Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z6556,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z172,Z3811,Z7383,Z172⟩,⟨Z802,Z4911,Z802,Z802⟩,⟨(R u64 Z1625 64),(R Z5745 u126 126),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2579 49),Z6774,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z4147,Z7495,Z334⟩,⟨Z1108,Z5102,Z1108,Z1108⟩,⟨(R u108 Z1846 108),(R Z6054 u88 88),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u60 Z2958 60),Z6872,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z492,Z4494,(R Z7643 u88 88),Z492⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨(R u108 Z2164 108),(R Z6356 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3333,(R (R Z7074 u80 80) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7280,(R u1 Z36 1)⟩,⟨Z671,(R Z4783 u127 127),Z671,Z671⟩,⟨(R u93 Z1485 93),Z5608,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R Z6618 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7413 u80 80),(R u65 Z233 65)⟩,⟨(R Z933 u84 84),Z4968,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5800 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 (R u20 Z2637 20) 60),Z6795,(R u60 (R u20 Z2637 20) 60),(R u60 (R u20 Z2637 20) 60)⟩⟩,⟨⟨Z360,Z4194,Z7516,Z360⟩,⟨(R Z1144 u88 88),Z5128,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6126,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z3007 60),(R (R Z6934 u80 80) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z512,(R Z4552 u127 127),(R Z7689 u104 104),Z512⟩,⟨Z1358,(R Z5306 u127 127),Z1358,Z1358⟩,⟨(R u108 Z2223 108),Z6408,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3392,(R (R Z7110 u88 88) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7312 u104 104),(R u65 Z69 65)⟩,⟨Z746,Z4831,Z746,Z746⟩,⟨(R u29 Z1501 29),Z5656,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z6721,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3992,(R Z7434 u80 80),Z281⟩,⟨(R u20 Z996 20),Z5002,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨(R u120 Z2763 120),(R Z6818 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z377,(R Z4251 u127 127),Z7552,Z377⟩,⟨Z1192,Z5158,Z1192,Z1192⟩,⟨Z1975,Z6212,Z1975,Z1975⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6965,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z547,(R Z4666 u126 126),Z7738,Z547⟩,⟨Z1392,Z5467,Z1392,Z1392⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6456 u88 88),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨Z3455,(R Z7176 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,Z7344,(R u65 Z117 65)⟩,⟨Z784,Z4869,Z784,Z784⟩,⟨(R u29 Z1555 29),(R Z5701 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),Z6745,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,Z4083,(R Z7458 u80 80),Z297⟩,⟨(R u20 Z1013 20),(R Z5050 u127 127),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u103 Z1810 103),(R Z5998 u104 104),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u120 Z2867 120),(R Z6840 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4402,Z7591,(R u65 Z452 65)⟩,⟨(R Z1225 u56 56),(R Z5220 u126 126),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z6300 u80 80),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7011 u104 104),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z567,(R (R Z4731 u126 126) u127 127),Z7784,Z567⟩,⟨(R u20 Z1415 20),Z5511,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2318 109),Z6500,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3505,Z7205,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7248,(R u65 Z23 65)⟩,⟨(R u108 Z601 108),Z4763,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5576 u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2339 45),Z6578,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z185,Z3818,Z7395,Z185⟩,⟨(R u113 (R u65 Z872 65) 113),Z4926,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5756,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2591 49),(R Z6780 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4152,(R Z7501 u88 88),(R u103 Z341 103)⟩,⟨Z1117,Z5109,Z1117,Z1117⟩,⟨(R u108 Z1853 108),Z6064,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u60 Z2962 60),Z6887,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z498,(R Z4512 u127 127),(R Z7650 u88 88),Z498⟩,⟨Z1333,Z5271,Z1333,Z1333⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨Z3341,Z7082,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7290,(R u1 Z40 1)⟩,⟨Z694,Z4804,Z694,Z694⟩,⟨(R u93 Z1489 93),(R Z5616 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6656,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z256,Z3878,(R Z7419 u80 80),Z256⟩,⟨Z979,(R Z4978 u127 127),Z979,Z979⟩,⟨Z1730,(R Z5809 u126 126),Z1730,Z1730⟩,⟨(R (R Z2678 u84 84) u124 124),Z6800,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z364,Z4208,Z7525,Z364⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨Z1940,Z6150,Z1940,Z1940⟩,⟨Z3045,(R Z6940 u80 80),Z3045,Z3045⟩⟩,⟨⟨Z528,Z4563,(R Z7697 u104 104),Z528⟩,⟨Z1369,Z5425,Z1369,Z1369⟩,⟨Z2241,(R Z6418 u104 104),Z2241,Z2241⟩,⟨Z3417,(R Z7129 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z7320 u88 88),Z88⟩,⟨Z767,(R Z4847 u126 126),Z767,Z767⟩,⟨(R u29 Z1506 29),(R Z5662 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),Z6726,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z4016,(R Z7439 u80 80),Z285⟩,⟨(R u20 Z1000 20),(R Z5011 u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1773,Z5974,Z1773,Z1773⟩,⟨(R u120 Z2776 120),(R Z6823 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4322,Z7564,(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1197 u88 88),(R Z5164 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2021 103),(R Z6235 u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z6976 u88 88),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z554,(R Z4672 u127 127),(R Z7745 u104 104),Z554⟩,⟨Z1396,Z5475,Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,Z7186,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7353,(R u65 Z127 65)⟩,⟨Z788,Z4884,Z788,Z788⟩,⟨(R u29 Z1566 29),Z5712,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R Z6752 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z303,Z4096,(R (R Z7465 u80 80) u104 104),Z303⟩,⟨(R u29 Z1057 29),Z5066,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,Z6010,Z1821,Z1821⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),Z6846,(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z466,Z4427,Z7603,Z466⟩,⟨(R u93 Z1281 93),Z5235,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z6312 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z3280 64),Z7025,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z573,Z4736,(R Z7805 u104 104),Z573⟩,⟨(R u60 Z1420 60),Z5526,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),Z6512,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3515,Z7212,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,(R Z7228 u88 88),(R u1 Z4 1)⟩,⟨Z586,(R Z4749 u126 126),Z7835,Z586⟩,⟨(R u60 Z1426 60),Z5537,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2328 109),(R Z6538 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z141,Z3761,(R Z7362 u104 104),Z141⟩,⟨Z793,(R Z4896 u126 126),Z793,Z793⟩,⟨(R u93 Z1581 93),(R Z5723 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),Z6759,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4118 u127 127),(R Z7484 u80 80),(R Z325 u39 39)⟩,⟨(R u93 Z1083 93),Z5091,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z6024,Z1830,Z1830⟩,⟨(R u113 Z2934 113),Z6854,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z477,(R Z4462 u126 126),Z7630,Z477⟩,⟨(R u93 Z1299 93),(R Z5245 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),(R Z6332 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3320,Z7055,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7259,(R u65 Z28 65)⟩,⟨(R Z612 u80 80),Z4771,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z5589,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),Z6592,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3830,(R Z7402 u80 80),(R Z192 u84 84)⟩,⟨Z908,Z4952,Z908,Z908⟩,⟨Z1659,(R Z5773 u127 127),Z1659,Z1659⟩,⟨(R u113 Z2612 113),(R (R Z6785 u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z4164,(R Z7507 u88 88),Z353⟩,⟨Z1131,Z5117,Z1131,Z1131⟩,⟨(R u108 Z1864 108),Z6078,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6905 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z505,Z4531,(R (R Z7664 u88 88) u104 104),Z505⟩,⟨Z1348,(R Z5284 u127 127),Z1348,Z1348⟩,⟨(R Z2211 u44 44),Z6382,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3372,(R Z7087 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z7302 u80 80),(R u65 Z62 65)⟩,⟨(R Z719 u80 80),Z4817,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5637 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u64 Z2455 64),Z6682,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z267,Z3883,(R (R Z7425 u80 80) u88 88),Z267⟩,⟨Z988,Z4986,Z988,Z988⟩,⟨Z1737,(R Z5845 u126 126),Z1737,Z1737⟩,⟨(R u113 Z2720 113),Z6807,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z4220,Z7536,Z369⟩,⟨Z1169,(R Z5147 u127 127),Z1169,Z1169⟩,⟨Z1967,Z6190,Z1967,Z1967⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6947 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z539,Z4600,(R Z7709 u104 104),Z539⟩,⟨Z1382,Z5438,Z1382,Z1382⟩,⟨(R u108 Z2275 108),Z6432,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3433,(R Z7146 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,(R Z7332 u88 88),(R u1 Z99 1)⟩,⟨Z776,Z4854,Z776,Z776⟩,⟨(R u93 Z1527 93),(R Z5671 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),Z6734,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z290,(R Z4044 u126 126),(R Z7447 u80 80),Z290⟩,⟨(R u20 Z1005 20),(R Z5027 u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1789,(R Z5984 u88 88),Z1789,Z1789⟩,⟨(R (R Z2810 u39 39) u56 56),Z6830,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4350,(R Z7573 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1206 20),(R Z5185 u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6256,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u64 Z3169 64),Z6989,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z560,(R Z4702 u126 126),Z7761,Z560⟩,⟨Z1407,Z5494,Z1407,Z1407⟩,⟨(R u45 Z2307 45),(R Z6478 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3469,(R Z7193 u80 80),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R Z7235 u88 88),(R u1 Z12 1)⟩,⟨(R Z590 u44 44),Z4754,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5545,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2332 45),Z6550,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3773,(R Z7371 u104 104),(R u20 Z160 20)⟩,⟨Z797,Z4906,Z797,Z797⟩,⟨(R u93 Z1593 93),Z5738,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),Z6769,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z4124,Z7491,Z331⟩,⟨Z1098,Z5097,Z1098,Z1098⟩,⟨(R Z1840 u44 44),(R Z6044 u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u60 Z2949 60),(R Z6861 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z488,Z4480,(R Z7638 u88 88),Z488⟩,⟨Z1321,Z5259,Z1321,Z1321⟩,⟨(R Z2157 u44 44),Z6350,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3326,(R Z7068 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7269 u104 104),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4777,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),Z5601,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R Z6610 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R Z7408 u80 80),(R u65 Z226 65)⟩,⟨(R Z930 u84 84),Z4961,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5782 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6791 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,(R Z4184 u126 126),Z7512,Z357⟩,⟨Z1141,(R Z5125 u126 126),Z1141,Z1141⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6090,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2999,Z6930,Z2999,Z2999⟩⟩,⟨⟨Z509,(R Z4548 u126 126),(R Z7683 u88 88),Z509⟩,⟨Z1355,(R Z5301 u126 126),Z1355,Z1355⟩,⟨(R u108 Z2219 108),(R Z6403 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3384,(R Z7095 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,Z7309,(R u65 Z66 65)⟩,⟨Z724,(R Z4825 u127 127),Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z5652 u126 126) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2498 49),(R Z6716 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z275,Z3980,(R (R Z7430 u80 80) u88 88),Z275⟩,⟨(R u20 Z993 20),Z4997,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1756,(R Z5856 u127 127),Z1756,Z1756⟩,⟨(R Z2755 u56 56),Z6812,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z373,(R Z4246 u126 126),(R Z7542 u104 104),Z373⟩,⟨Z1187,Z5152,Z1187,Z1187⟩,⟨(R Z1972 u104 104),(R Z6202 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6951 u104 104),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z544,(R Z4619 u127 127),(R Z7733 u104 104),Z544⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨(R u108 Z2283 108),(R Z6450 u88 88),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3451,Z7165,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7340 u88 88),(R u1 Z104 1)⟩,⟨Z781,Z4863,Z781,Z781⟩,⟨(R u93 Z1532 93),Z5693,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),(R Z6740 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,Z4066,(R (R Z7453 u80 80) u104 104),Z294⟩,⟨(R u20 Z1009 20),(R Z5045 u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u103 Z1798 103),Z5992,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6836,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4374,Z7579,(R u65 Z440 65)⟩,⟨(R u20 Z1213 20),Z5213,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2043,Z6272,Z2043,Z2043⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7004,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z564,(R Z4707 u127 127),(R Z7773 u104 104),Z564⟩,⟨Z1411,(R Z5502 u127 127),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R Z6488 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3500,(R Z7200 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7243,(R u65 Z20 65)⟩,⟨(R u108 Z595 108),Z4758,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1442,(R Z5558 u127 127),Z1442,Z1442⟩,⟨(R u45 Z2336 45),Z6560,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z174,Z3813,Z7385,Z174⟩,⟨(R u49 (R u1 Z840 1) 49),Z4916,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1626 64),(R Z5746 u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2586 49),Z6776,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4148,Z7496,(R u103 Z335 103)⟩,⟨Z1111,Z5104,Z1111,Z1111⟩,⟨Z1847,(R Z6056 u88 88),Z1847,Z1847⟩,⟨(R u60 Z2959 60),Z6876,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z495,(R Z4506 u126 126),(R (R Z7644 u88 88) u104 104),Z495⟩,⟨Z1328,(R Z5266 u126 126),Z1328,Z1328⟩,⟨(R u108 Z2176 108),Z6358,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3335,(R Z7078 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7281,(R u1 Z37 1)⟩,⟨Z682,Z4799,Z682,Z682⟩,⟨(R u93 Z1486 93),Z5610,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R Z6620 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z244,Z3875,(R (R Z7415 u80 80) u104 104),Z244⟩,⟨Z934,Z4969,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5801 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6796,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z361,Z4198,Z7520,Z361⟩,⟨(R Z1145 u88 88),Z5132,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,(R Z6138 u104 104),Z1924,Z1924⟩,⟨(R u60 Z3009 60),(R Z6935 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z518,Z4553,Z7691,Z518⟩,⟨Z1359,(R (R Z5312 u126 126) u127 127),Z1359,Z1359⟩,⟨(R u108 Z2224 108),Z6410,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3393,(R Z7115 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,Z7314,(R u65 Z70 65)⟩,⟨Z747,Z4833,Z747,Z747⟩,⟨(R u29 Z1502 29),Z5657,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z6722,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3998,(R Z7435 u80 80),Z282⟩,⟨(R u20 Z997 20),Z5005,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1762,Z5958,Z1762,Z1762⟩,⟨(R u120 Z2764 120),(R Z6819 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z378,(R Z4252 u127 127),Z7554,Z378⟩,⟨Z1193,Z5159,Z1193,Z1193⟩,⟨(R Z1976 u104 104),Z6214,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6968,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z548,(R Z4667 u126 126),Z7739,Z548⟩,⟨Z1393,(R Z5471 u126 126),Z1393,Z1393⟩,⟨(R (R u108 Z2292 108) u124 124),(R Z6458 u88 88),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨Z3456,(R Z7180 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R Z7345 u104 104),(R u65 Z118 65)⟩,⟨Z785,Z4871,Z785,Z785⟩,⟨(R u29 Z1556 29),(R (R Z5707 u126 126) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6746,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z4087,(R Z7459 u80 80),Z298⟩,⟨Z1042,(R (R Z5056 u126 126) u127 127),Z1042,Z1042⟩,⟨Z1815,(R Z6000 u104 104),Z1815,Z1815⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6842,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z455,(R Z4414 u126 126),Z7594,Z455⟩,⟨Z1254,Z5224,Z1254,Z1254⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6302 u80 80) u88 88),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7013 u104 104),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z568,(R (R Z4732 u126 126) u127 127),Z7785,Z568⟩,⟨Z1416,Z5521,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R Z6502 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,Z7206,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7249 u104 104),(R u65 Z24 65)⟩,⟨Z605,(R Z4766 u126 126),Z605,Z605⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5579 u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2356 109),Z6580,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3820,(R Z7398 u80 80),(R Z188 u84 84)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4927,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5759 u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2602 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z4155,(R Z7502 u88 88),Z343⟩,⟨Z1119,Z5110,Z1119,Z1119⟩,⟨Z1854,Z6066,Z1854,Z1854⟩,⟨Z2965,(R Z6889 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z499,Z4519,(R (R Z7652 u88 88) u104 104),Z499⟩,⟨Z1335,(R Z5275 u126 126),Z1335,Z1335⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,⟨Z3351,(R Z7083 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z7293 u80 80),(R u1 Z41 1)⟩,⟨Z695,Z4806,Z695,Z695⟩,⟨(R u93 Z1490 93),Z5618,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6658,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z261,Z3879,(R Z7420 u80 80),Z261⟩,⟨(R Z983 u84 84),Z4980,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1733,(R Z5810 u127 127),Z1733,Z1733⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,Z4211,Z7528,Z365⟩,⟨Z1154,Z5141,Z1154,Z1154⟩,⟨Z1943,Z6178,Z1943,Z1943⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6941 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z530,(R Z4583 u126 126),Z7699,Z530⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,⟨(R u108 Z2269 108),(R Z6420 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3422,Z7132,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,Z7323,(R u1 Z89 1)⟩,⟨(R Z771 u80 80),(R Z4848 u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1507 29),Z5663,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2513 113),Z6729,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z286,Z4023,(R Z7441 u80 80),Z286⟩,⟨(R u20 Z1001 20),Z5014,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1774,Z5976,Z1774,Z1774⟩,⟨(R Z2785 u126 126),(R Z6824 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4334,(R Z7567 u88 88),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1198 u88 88),(R Z5176 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2022 103),(R Z6236 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6979 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z555,(R Z4686 u126 126),(R Z7746 u104 104),Z555⟩,⟨Z1400,Z5476,Z1400,Z1400⟩,⟨(R u45 Z2298 45),(R Z6470 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3463,(R Z7188 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7354 u104 104),(R u65 Z128 65)⟩,⟨Z789,(R Z4887 u126 126),Z789,Z789⟩,⟨(R u29 Z1567 29),(R Z5715 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),Z6754,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,Z4099,(R (R Z7466 u80 80) u104 104),Z308⟩,⟨(R u93 Z1070 93),Z5067,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z6012,Z1822,Z1822⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z6848 u104 104),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z471,Z4442,(R Z7606 u104 104),Z471⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),(R Z6314 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7028,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z576,Z4738,(R Z7806 u104 104),Z576⟩,⟨(R u20 Z1421 20),Z5527,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2323 109),Z6514,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,Z7217,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R (R Z7230 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R Z587 u44 44),(R Z4750 u127 127),Z7840,(R Z587 u44 44)⟩,⟨(R u20 Z1427 20),(R Z5540 u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2329,(R Z6540 u104 104),Z2329,Z2329⟩⟩,⟨⟨(R u20 Z147 20),Z3763,Z7364,(R u20 Z147 20)⟩,⟨Z794,(R Z4897 u127 127),Z794,Z794⟩,⟨(R u93 Z1582 93),(R Z5724 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z6761,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,(R Z4119 u127 127),(R Z7486 u80 80),Z328⟩,⟨Z1091,Z5092,Z1091,Z1091⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨(R u113 Z2939 113),(R Z6857 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z478,(R Z4466 u127 127),(R Z7633 u88 88),Z478⟩,⟨Z1304,Z5248,Z1304,Z1304⟩,⟨Z2133,(R Z6334 u80 80),Z2133,Z2133⟩,⟨Z3321,(R Z7056 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7262,(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4773,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1472 29),Z5593,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2364 109),Z6596,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3854,(R (R Z7403 u80 80) u104 104),(R Z193 u84 84)⟩,⟨Z926,Z4953,Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5777 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6787 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z4170,(R Z7508 u88 88),Z354⟩,⟨Z1138,Z5118,Z1138,Z1138⟩,⟨(R Z1867 u104 104),Z6080,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6909 u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z506,(R Z4545 u126 126),(R (R Z7665 u88 88) u104 104),Z506⟩,⟨Z1349,Z5293,Z1349,Z1349⟩,⟨(R Z2212 u44 44),Z6386,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,Z7089,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z7305 u80 80),(R u65 Z63 65)⟩,⟨(R Z720 u80 80),Z4819,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5641 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2457 u44 44),Z6684,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z269,Z3885,(R (R (R Z7426 u80 80) u88 88) u104 104),Z269⟩,⟨(R u20 Z990 20),(R Z4989 u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1749,(R Z5846 u127 127),Z1749,Z1749⟩,⟨Z2731,Z6808,Z2731,Z2731⟩⟩,⟨⟨Z370,Z4227,Z7537,Z370⟩,⟨Z1170,Z5148,Z1170,Z1170⟩,⟨Z1968,Z6194,Z1968,Z1968⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6948,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z541,(R Z4615 u126 126),(R Z7710 u104 104),Z541⟩,⟨Z1383,Z5444,Z1383,Z1383⟩,⟨(R u108 Z2277 108),Z6434,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3434,(R Z7147 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7334 u88 88),(R u1 Z100 1)⟩,⟨Z778,(R Z4857 u126 126),Z778,Z778⟩,⟨(R u93 Z1528 93),Z5673,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z6735,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z291,(R Z4047 u127 127),(R Z7448 u80 80),Z291⟩,⟨(R u20 Z1006 20),(R Z5028 u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1791 u39 39),Z5986,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6831 u104 104),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z406,(R Z4362 u126 126),(R Z7575 u88 88),Z406⟩,⟨(R u20 Z1207 20),(R Z5186 u127 127),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6258,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3183,Z6990,Z3183,Z3183⟩⟩,⟨⟨Z561,(R Z4703 u126 126),Z7766,Z561⟩,⟨Z1408,(R Z5497 u126 126),Z1408,Z1408⟩,⟨(R u45 Z2312 45),(R Z6482 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3471,(R (R Z7194 u80 80) u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z7236 u88 88),(R u1 Z15 1)⟩,⟨(R Z591 u44 44),Z4755,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u60 Z1432 60),(R Z5549 u126 126),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2333 45),Z6552,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3774,(R Z7372 u104 104),(R u20 Z161 20)⟩,⟨Z798,Z4907,Z798,Z798⟩,⟨Z1623,(R Z5741 u126 126),Z1623,Z1623⟩,⟨(R u49 Z2577 49),Z6770,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z332,Z4130,Z7492,Z332⟩,⟨Z1099,(R Z5100 u126 126),Z1099,Z1099⟩,⟨(R Z1842 u44 44),Z6046,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u60 Z2950 60),Z6869,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z489,Z4487,(R Z7640 u88 88),Z489⟩,⟨Z1322,Z5261,Z1322,Z1322⟩,⟨(R Z2158 u44 44),(R Z6354 u88 88),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3327,(R Z7069 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7270 u104 104),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4779,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5603,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2386 45),(R Z6612 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7409 u80 80),(R u65 Z227 65)⟩,⟨(R Z931 u84 84),(R Z4964 u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5788 u126 126) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),Z6793,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z358,(R Z4187 u127 127),Z7513,Z358⟩,⟨(R Z1142 u88 88),(R Z5126 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6110 u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z3005 60),(R Z6932 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z510,(R Z4550 u127 127),(R Z7685 u88 88),Z510⟩,⟨Z1356,(R Z5302 u127 127),Z1356,Z1356⟩,⟨(R u108 Z2220 108),(R Z6404 u88 88),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3385,Z7096,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,Z7310,(R u65 Z67 65)⟩,⟨Z729,Z4827,Z729,Z729⟩,⟨(R u93 Z1499 93),Z5653,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6718,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3983,(R (R Z7431 u80 80) u88 88),Z276⟩,⟨(R u20 Z994 20),(R Z5000 u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1759,(R (R Z5862 u126 126) u127 127),Z1759,Z1759⟩,⟨(R Z2757 u56 56),Z6813,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z374,(R Z4247 u126 126),(R Z7543 u104 104),Z374⟩,⟨Z1190,(R Z5155 u126 126),Z1190,Z1190⟩,⟨(R Z1973 u104 104),(R Z6204 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6953,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z545,(R Z4620 u127 127),Z7735,Z545⟩,⟨Z1390,(R Z5462 u126 126),Z1390,Z1390⟩,⟨(R u108 Z2286 108),(R Z6452 u88 88),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3452,Z7170,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3721,(R Z7341 u88 88),(R u65 Z115 65)⟩,⟨Z782,(R Z4866 u126 126),Z782,Z782⟩,⟨(R u93 Z1534 93),(R Z5696 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),Z6742,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z4070,(R Z7455 u80 80),Z295⟩,⟨(R u20 Z1010 20),(R Z5046 u127 127),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u103 Z1808 103),Z5994,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6837,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4396,Z7582,(R u65 Z441 65)⟩,⟨Z1215,Z5216,Z1215,Z1215⟩,⟨Z2045,(R Z6294 u80 80),Z2045,Z2045⟩,⟨(R u64 Z3267 64),Z7007,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z565,(R Z4708 u127 127),(R Z7774 u104 104),Z565⟩,⟨Z1412,(R (R Z5508 u126 126) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6494,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3501,Z7202,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7245,(R u65 Z21 65)⟩,⟨Z599,Z4759,Z599,Z599⟩,⟨Z1445,Z5572,Z1445,Z1445⟩,⟨(R u45 Z2337 45),Z6564,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z178,Z3816,Z7386,Z178⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4919 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R (R Z5752 u126 126) u127 127),Z1627,Z1627⟩,⟨(R u49 Z2587 49),Z6777,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4150,Z7498,(R u103 Z336 103)⟩,⟨Z1114,Z5105,Z1114,Z1114⟩,⟨Z1848,Z6058,Z1848,Z1848⟩,⟨(R u60 Z2960 60),Z6881,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z496,(R Z4510 u127 127),(R Z7646 u88 88),Z496⟩,⟨Z1329,(R Z5267 u127 127),Z1329,Z1329⟩,⟨(R u108 Z2177 108),Z6360,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3337,(R Z7079 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7284,(R u1 Z38 1)⟩,⟨Z692,Z4802,Z692,Z692⟩,⟨(R u93 Z1487 93),Z5611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z6624 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z247,Z3876,(R Z7417 u80 80),Z247⟩,⟨(R u20 Z941 20),Z4974,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,(R Z5805 u126 126),Z1712,Z1712⟩,⟨(R u120 Z2660 120),Z6797,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z362,Z4202,Z7522,Z362⟩,⟨Z1146,(R Z5137 u127 127),Z1146,Z1146⟩,⟨Z1936,(R Z6140 u104 104),Z1936,Z1936⟩,⟨Z3018,(R Z6936 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z519,Z4555,Z7694,Z519⟩,⟨Z1360,Z5420,Z1360,Z1360⟩,⟨(R u108 Z2225 108),Z6412,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3395,(R Z7120 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,Z7317,(R u65 Z71 65)⟩,⟨Z748,(R Z4836 u126 126),Z748,Z748⟩,⟨(R u29 Z1503 29),Z5658,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),(R Z6723 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z283,Z4003,(R (R Z7436 u80 80) u104 104),Z283⟩,⟨(R u20 Z998 20),Z5007,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1763,Z5966,Z1763,Z1763⟩,⟨(R u120 Z2772 120),(R Z6820 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z379,Z4314,Z7555,Z379⟩,⟨(R Z1195 u88 88),Z5160,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2016 103),Z6218,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3067 60),(R Z6971 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z550,(R Z4668 u126 126),(R Z7742 u104 104),Z550⟩,⟨Z1394,(R Z5472 u127 127),Z1394,Z1394⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z6460 u88 88),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3458,Z7183,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7348,(R u65 Z125 65)⟩,⟨Z786,(R Z4874 u126 126),Z786,Z786⟩,⟨(R u29 Z1564 29),Z5710,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),(R Z6749 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z299,Z4088,(R (R Z7462 u80 80) u104 104),Z299⟩,⟨(R u29 Z1044 29),Z5062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z6006,Z1818,Z1818⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6843,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z459,(R Z4418 u127 127),Z7595,Z459⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6306 u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7014 u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z570,Z4733,Z7789,Z570⟩,⟨(R u60 Z1417 60),Z5522,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),(R Z6504 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3510,(R Z7207 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7251,(R u65 Z25 65)⟩,⟨(R u108 Z606 108),(R Z4767 u127 127),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5580 u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z6582,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z189,Z3821,(R (R Z7399 u80 80) u88 88),Z189⟩,⟨(R u113 (R u65 Z876 65) 113),Z4932,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5760 u127 127),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6782 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4156,(R Z7503 u88 88),(R u103 Z344 103)⟩,⟨Z1120,(R Z5113 u126 126),Z1120,Z1120⟩,⟨(R u108 Z1858 108),Z6068,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2982,(R Z6893 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z502,Z4520,(R Z7654 u88 88),Z502⟩,⟨Z1336,(R Z5276 u127 127),Z1336,Z1336⟩,⟨Z2189,(R Z6370 u104 104),Z2189,Z2189⟩,⟨Z3352,Z7084,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R Z7294 u80 80),(R u1 Z42 1)⟩,⟨Z696,(R Z4811 u126 126),Z696,Z696⟩,⟨(R u93 Z1491 93),Z5632,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6660,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z262,Z3880,(R Z7421 u80 80),Z262⟩,⟨(R Z984 u84 84),Z4981,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1734,(R (R Z5816 u126 126) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2708 113),Z6803,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z4212,Z7529,Z366⟩,⟨Z1155,Z5142,Z1155,Z1155⟩,⟨Z1946,Z6182,Z1946,Z1946⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6943 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z4587 u127 127),Z7702,Z531⟩,⟨Z1374,Z5433,Z1374,Z1374⟩,⟨(R u108 Z2270 108),Z6426,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3425,(R Z7137 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R Z7324 u104 104),(R u1 Z90 1)⟩,⟨(R Z772 u80 80),Z4849,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1508 29),Z5665,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),Z6731,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z287,Z4024,(R Z7442 u80 80),Z287⟩,⟨(R u20 Z1002 20),Z5016,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1786 u39 39),Z5978,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2787,(R Z6826 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4336,(R Z7568 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1199 u88 88),(R Z5177 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6238,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6980 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z557,(R Z4687 u126 126),Z7754,Z557⟩,⟨Z1401,(R Z5479 u126 126),Z1401,Z1401⟩,⟨(R u45 Z2302 45),(R Z6472 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3464,(R Z7189 u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7356,(R u65 Z129 65)⟩,⟨Z790,(R Z4888 u127 127),Z790,Z790⟩,⟨(R u29 Z1568 29),(R Z5716 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),Z6755,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,(R Z4114 u126 126),(R Z7476 u80 80),Z321⟩,⟨(R u93 Z1076 93),Z5068,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z6014,Z1824,Z1824⟩,⟨(R u49 Z2895 49),Z6850,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,Z4443,Z7618,Z472⟩,⟨(R u93 Z1287 93),Z5237,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),(R (R Z6318 u80 80) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3317,Z7029,Z3317,Z3317⟩⟩,⟨⟨Z577,Z4740,(R Z7809 u104 104),Z577⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5531 u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,(R Z7219 u104 104),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,(R Z7232 u88 88),(R u1 Z6 1)⟩,⟨(R Z588 u44 44),Z4751,Z7844,(R Z588 u44 44)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5542,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2330 45),Z6546,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u20 Z158 20),Z3765,Z7365,(R u20 Z158 20)⟩,⟨Z795,(R (R Z4903 u126 126) u127 127),Z795,Z795⟩,⟨(R u93 Z1590 93),Z5733,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R Z6764 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,(R Z4120 u127 127),(R Z7489 u88 88),Z329⟩,⟨Z1095,Z5093,Z1095,Z1095⟩,⟨Z1834,Z6034,Z1834,Z1834⟩,⟨Z2942,(R Z6858 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z483,(R Z4467 u127 127),(R (R Z7635 u88 88) u104 104),Z483⟩,⟨Z1307,Z5249,Z1307,Z1307⟩,⟨Z2136,(R Z6342 u80 80),Z2136,Z2136⟩,⟨Z3323,(R Z7060 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7263,(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4774,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5598,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2381 u126 126),(R Z6606 u104 104),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R Z7405 u80 80),(R u1 Z195 1)⟩,⟨Z927,Z4954,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5778 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6788 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z355,(R Z4182 u126 126),(R Z7509 u88 88),Z355⟩,⟨Z1139,Z5120,Z1139,Z1139⟩,⟨(R u45 Z1879 45),Z6082,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2996 u124 124),Z6918,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z507,(R Z4546 u126 126),(R Z7675 u88 88),Z507⟩,⟨Z1353,(R Z5296 u126 126),Z1353,Z1353⟩,⟨(R Z2214 u44 44),Z6391,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3375,Z7092,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,Z7307,(R u65 Z64 65)⟩,⟨(R Z721 u80 80),Z4821,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5645 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6704,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z270,Z3975,(R (R Z7428 u80 80) u88 88),Z270⟩,⟨(R u20 Z991 20),(R Z4990 u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1750,(R (R Z5852 u126 126) u127 127),Z1750,Z1750⟩,⟨Z2734,Z6809,Z2734,Z2734⟩⟩,⟨⟨Z371,Z4228,(R Z7540 u104 104),Z371⟩,⟨Z1172,Z5150,Z1172,Z1172⟩,⟨Z1969,Z6196,Z1969,Z1969⟩,⟨(R u60 Z3054 60),Z6949,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z542,(R Z4616 u126 126),Z7720,Z542⟩,⟨Z1384,Z5448,Z1384,Z1384⟩,⟨(R u108 Z2279 108),Z6438,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3436,(R Z7149 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R (R Z7335 u88 88) u104 104),(R u1 Z101 1)⟩,⟨Z779,(R Z4858 u127 127),Z779,Z779⟩,⟨(R u93 Z1529 93),Z5674,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),(R Z6736 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z292,Z4051,(R Z7450 u80 80),Z292⟩,⟨(R u20 Z1007 20),(R Z5040 u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1796 103),Z5988,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6833,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4366 u127 127),(R Z7576 u88 88),(R u1 Z408 1)⟩,⟨Z1209,(R (R Z5192 u126 126) u127 127),Z1209,Z1209⟩,⟨(R u103 Z2029 103),(R Z6262 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 Z3216 64),(R Z6993 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z562,(R Z4704 u126 126),(R Z7770 u104 104),Z562⟩,⟨Z1409,(R Z5498 u127 127),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z6484 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3472,(R Z7197 u80 80),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3568,Z7238,(R u1 Z18 1)⟩,⟨Z593,Z4756,Z593,Z593⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5550 u127 127),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2334 45),Z6554,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3810,(R Z7375 u104 104),Z163⟩,⟨Z799,Z4910,Z799,Z799⟩,⟨(R u64 Z1624 64),(R Z5742 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2578 49),(R Z6771 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4138,(R Z7493 u104 104),(R u103 Z333 103)⟩,⟨Z1107,(R Z5101 u127 127),Z1107,Z1107⟩,⟨(R Z1843 u44 44),Z6050,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2952,Z6871,Z2952,Z2952⟩⟩,⟨⟨Z491,Z4492,(R Z7641 u88 88),Z491⟩,⟨Z1323,Z5262,Z1323,Z1323⟩,⟨(R Z2159 u44 44),(R Z6355 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3328,(R (R Z7070 u80 80) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7278,Z35⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4782 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5606 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),(R Z6616 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R (R Z7411 u80 80) u88 88),(R u65 Z232 65)⟩,⟨(R Z932 u84 84),(R Z4965 u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5796,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,(R Z6794 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z359,(R Z4188 u127 127),(R Z7514 u104 104),Z359⟩,⟨(R Z1143 u88 88),Z5127,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6122 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 Z3006 60),(R Z6933 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z511,(R Z4551 u127 127),Z7688,Z511⟩,⟨Z1357,(R Z5305 u126 126),Z1357,Z1357⟩,⟨(R u108 Z2222 108),Z6406,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3386,(R Z7107 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,Z7311,(R u65 Z68 65)⟩,⟨Z745,Z4828,Z745,Z745⟩,⟨Z1500,Z5654,Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6719 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3984,(R (R Z7432 u80 80) u88 88),Z277⟩,⟨(R u20 Z995 20),(R Z5001 u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1760,(R (R Z5868 u126 126) u127 127),Z1760,Z1760⟩,⟨(R Z2760 u56 56),Z6815,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z375,(R Z4250 u127 127),(R Z7544 u104 104),Z375⟩,⟨Z1191,(R Z5156 u127 127),Z1191,Z1191⟩,⟨(R Z1974 u104 104),Z6210,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z3061 60),Z6957,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z546,Z4651,Z7736,Z546⟩,⟨Z1391,Z5464,Z1391,Z1391⟩,⟨(R (R u108 Z2289 108) u124 124),(R Z6454 u88 88),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3454,Z7174,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,Z7343,(R u65 Z116 65)⟩,⟨Z783,(R Z4867 u127 127),Z783,Z783⟩,⟨Z1553,(R Z5700 u126 126),Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z6743,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z4079,(R Z7456 u80 80),Z296⟩,⟨(R u20 Z1011 20),(R Z5049 u126 126),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u103 Z1809 103),Z5996,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2832 103),Z6839,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4398,Z7586,(R u65 Z447 65)⟩,⟨(R u20 Z1218 20),Z5217,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2048,(R Z6298 u80 80),Z2048,Z2048⟩,⟨(R u64 Z3268 64),(R Z7010 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z566,(R (R Z4730 u126 126) u127 127),Z7782,Z566⟩,⟨Z1413,Z5510,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6496,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3503,(R Z7203 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7246,(R u65 Z22 65)⟩,⟨(R u108 Z600 108),Z4761,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1451,(R Z5575 u126 126),Z1451,Z1451⟩,⟨(R u45 Z2338 45),(R Z6572 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z180,Z3817,Z7390,Z180⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4920 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5754,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R Z6779 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z4151,Z7499,Z340⟩,⟨Z1116,Z5108,Z1116,Z1116⟩,⟨(R u108 Z1852 108),Z6062,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u60 Z2961 60),(R Z6886 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z497,(R Z4511 u127 127),(R Z7649 u88 88),Z497⟩,⟨Z1330,Z5268,Z1330,Z1330⟩,⟨(R u108 Z2178 108),Z6362,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3339,(R Z7080 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7285,(R u1 Z39 1)⟩,⟨Z693,Z4803,Z693,Z693⟩,⟨(R u93 Z1488 93),(R Z5615 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6654,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z255,Z3877,(R Z7418 u80 80),Z255⟩,⟨Z962,(R Z4977 u126 126),Z962,Z962⟩,⟨Z1723,(R Z5806 u127 127),Z1723,Z1723⟩,⟨(R u120 Z2666 120),(R Z6798 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z363,Z4206,(R Z7523 u104 104),Z363⟩,⟨(R Z1147 u88 88),Z5138,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z6146,Z1937,Z1937⟩,⟨Z3041,(R (R Z6938 u80 80) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z522,Z4556,Z7695,Z522⟩,⟨Z1368,Z5422,Z1368,Z1368⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z3413,Z7125,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z7318,Z87⟩,⟨Z750,(R Z4837 u127 127),Z750,Z750⟩,⟨(R u29 Z1505 29),(R Z5661 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6725,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z4008,(R Z7438 u80 80),Z284⟩,⟨(R u20 Z999 20),(R Z5010 u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,(R Z5970 u80 80),Z1765,Z1765⟩,⟨(R u120 Z2773 120),(R (R Z6821 u88 88) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z380,Z4318,Z7559,Z380⟩,⟨(R Z1196 u88 88),(R Z5163 u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2019 103),Z6226,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z6974 u88 88) u104 104),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z551,(R Z4671 u127 127),(R Z7743 u104 104),Z551⟩,⟨Z1395,Z5474,Z1395,Z1395⟩,⟨(R (R u108 Z2294 108) u124 124),(R (R Z6462 u88 88) u104 104),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨Z3460,Z7185,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,Z7351,(R u65 Z126 65)⟩,⟨Z787,(R Z4875 u127 127),Z787,Z787⟩,⟨(R u29 Z1565 29),Z5711,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),Z6750,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z4095,(R (R Z7463 u80 80) u104 104),Z300⟩,⟨(R u29 Z1056 29),Z5063,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1819,Z6008,Z1819,Z1819⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),Z6845,(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z465,Z4422,Z7599,Z465⟩,⟨(R u29 Z1261 29),Z5230,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2056 u56 56),(R Z6310 u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7024,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z571,Z4734,(R Z7803 u104 104),Z571⟩,⟨(R u20 Z1418 20),Z5523,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2321 109),Z6510,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3512,Z7209,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,Z7254,(R u65 Z26 65)⟩,⟨(R u108 Z607 108),Z4769,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5586 u126 126) u127 127),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6584,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3823,(R Z7400 u80 80),(R Z190 u84 84)⟩,⟨Z883,(R Z4935 u126 126),Z883,Z883⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5768,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2604 113),(R Z6783 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4162,(R (R Z7504 u88 88) u104 104),(R u103 Z346 103)⟩,⟨Z1127,(R Z5114 u127 127),Z1127,Z1127⟩,⟨(R u108 Z1859 108),(R Z6070 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2992,(R Z6902 u80 80),Z2992,Z2992⟩⟩,⟨⟨Z503,Z4527,(R (R Z7661 u88 88) u104 104),Z503⟩,⟨Z1344,Z5279,Z1344,Z1344⟩,⟨Z2209,(R Z6372 u104 104),Z2209,Z2209⟩,⟨Z3353,Z7085,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7295 u80 80) u88 88),(R u1 Z44 1)⟩,⟨Z714,(R Z4812 u127 127),Z714,Z714⟩,⟨(R u93 Z1492 93),Z5633,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6664,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z263,Z3881,(R (R Z7423 u80 80) u88 88),Z263⟩,⟨(R Z985 u84 84),Z4982,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1735,(R Z5841 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2713 113),Z6804,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z367,Z4213,(R Z7531 u104 104),Z367⟩,⟨Z1158,Z5143,Z1158,Z1158⟩,⟨Z1949,Z6184,Z1949,Z1949⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6944 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z533,Z4595,Z7703,Z533⟩,⟨Z1380,Z5434,Z1380,Z1380⟩,⟨(R u108 Z2272 108),Z6428,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3427,Z7140,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7328,(R u1 Z91 1)⟩,⟨(R Z773 u80 80),Z4850,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1509 29),Z5666,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6732,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z288,(R Z4042 u126 126),(R Z7444 u80 80),Z288⟩,⟨(R u20 Z1003 20),(R Z5019 u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1787 u39 39),Z5980,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2805,(R Z6827 u88 88),Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4342,(R (R Z7570 u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1202 20),(R Z5181 u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6246 u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6984 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,(R Z4691 u127 127),Z7756,Z558⟩,⟨Z1403,(R Z5480 u127 127),Z1403,Z1403⟩,⟨(R u45 Z2304 45),(R Z6474 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3465,(R (R Z7190 u80 80) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7357,(R u65 Z130 65)⟩,⟨Z791,(R Z4892 u126 126),Z791,Z791⟩,⟨(R u29 Z1569 29),Z5718,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),(R Z6756 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4115 u126 126),(R Z7477 u80 80),(R Z322 u39 39)⟩,⟨(R u93 Z1077 93),(R Z5071 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z6016,Z1825,Z1825⟩,⟨(R u113 Z2921 113),Z6851,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z4446,Z7620,Z475⟩,⟨(R u93 Z1292 93),Z5240,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),(R Z6326 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3318,Z7034,Z3318,Z3318⟩⟩,⟨⟨Z579,Z4741,(R Z7810 u104 104),Z579⟩,⟨(R u60 Z1423 60),Z5533,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2325 109),Z6534,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,Z7222,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29455 ok29455)
