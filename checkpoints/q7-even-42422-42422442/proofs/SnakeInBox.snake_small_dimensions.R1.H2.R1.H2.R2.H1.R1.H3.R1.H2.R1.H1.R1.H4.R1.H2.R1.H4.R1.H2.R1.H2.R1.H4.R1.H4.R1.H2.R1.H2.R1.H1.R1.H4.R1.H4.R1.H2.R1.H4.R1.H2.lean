import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s14973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7969732104954111623176) (lf 57349) (lf 57349)) (lf 125906229502117) (lf 14564384981) (lf 954875284275494988)) (node (node (lf 92919001391241) (lf 747687705076613156) (lf 92919001391241) (lf 92919001391241)) (lf 1417361) (lf 24160051240) (lf 783712107270209560)) (node (lf 43981606060040) (lf 2056383) (lf 3178857) (lf 7822239229252087496734)) (node (lf 118209782210711) (lf 990904631520952460) (lf 954848888547205148) (lf 1130485978969063432))) (node (node (node (lf 1335435) (lf 9396092940) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 2056413) (lf 783709907710050320)) (node (lf 24740957921293) (lf 101716973740181) (lf 1769656) (lf 954858788715397144)) (node (lf 46730922074131) (lf 1614019) (lf 3219847) (lf 7896161319033439420456)) (node (lf 101715094446217) (lf 15101206733) (lf 963857187447529502) (lf 1130511268542185492))) (node (node (node (lf 13221601413) (lf 17181081620) (lf 13221601413) (lf 13221601413)) (lf 468405150323884040) (lf 15101321431) (lf 7526983229984559317008)) (node (lf 112711552835717) (lf 105015777091751) (lf 3293449) (lf 6715389547731715719196)) (node (lf 117108525703317) (lf 15503909063) (lf 963849490866397200) (lf 8265105209906579554348)) (node (lf 1286173) (lf 48933972369429) (lf 1008898686447255592) (lf 13959913552))) (node (node (node (lf 11208351879) (lf 17181229094) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1153045214564942040) (lf 1008901983707070480)) (node (lf 96217938927759) (lf 101717107974297) (lf 3260743) (lf 8265105201110486532124)) (node (lf 47832447049751) (lf 118761216065672) (lf 954852741401444376) (lf 7896125296833490157620)) (node (lf 999903581552459918) (lf 5973401623) (lf 123158389964896) (lf 140754334285892)))) (node (node (node (node (lf 548883) (lf 7969741112153366380552) (lf 548883) (lf 548883)) (lf 8412526037914533249156) (lf 1777879) (lf 1008918477656555596)) (node (node (lf 6198790635083801870468) (lf 972867686445547556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557187603) (lf 630829) (lf 7822131139562495524888)) (node (lf 9731940489) (lf 12685058221) (lf 3342697) (lf 8265060166213724373022)) (node (lf 7896026205551422750854) (lf 663623) (lf 1008895937198424092) (lf 1130494775062216712))) (node (node (node (lf 7158066364012550996100) (lf 101164599672846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1384489) (lf 2056415) (lf 7895891089861657165840)) (node (lf 42334217805837) (lf 846777897163571364) (lf 2056427) (lf 7822239225953552613400)) (node (lf 46730922074117) (lf 1459212463857246274) (lf 702640711203520528) (lf 819750801236213804)) (node (lf 972861642219094152) (lf 1712273) (lf 1008913529518686238) (lf 1130522263792844822))) (node (node (node (lf 1105927) (lf 10067181590) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 6510280784) (lf 6715371526736136437776)) (node (lf 7527046280383705464964) (lf 855785096552530070) (lf 3326245) (lf 918829991964803100)) (node (lf 99516339626117) (lf 14027382981) (lf 1008913528579162128) (lf 963869287981432884)) (node (lf 103914386137229) (lf 5704818709) (lf 963864884029186092) (lf 2056296))) (node (node (node (lf 13356032135) (lf 12348883000) (lf 13356032135) (lf 13356032135)) (lf 11611234469) (lf 1892581) (lf 7896017190651223769104)) (node (lf 711647915559436422) (lf 12416622761) (lf 3178841) (lf 7527046288075924013086)) (node (lf 118207768879251) (lf 13758980235) (lf 1008889885857701912) (lf 7822338321638029361206)) (node (lf 319523) (lf 999917878962176198) (lf 954862087988478004) (lf 76974940848136)))) (node (node (node (node (lf 1204357) (lf 1153022668803866632) (lf 1204357) (lf 1204357)) (lf 1324087979945549858) (lf 14564368537) (lf 1008922875703066708)) (node (node (lf 9597722763) (lf 972868785957175334) (lf 9597722763) (lf 9597722763)) (lf 12282388627) (lf 137455262646450) (lf 7895963151853741735960)) (node (lf 1543675923) (lf 12819292335) (lf 3285391) (lf 6641602578033813061672)) (node (lf 48929945329673) (lf 1712209) (lf 774706001822973982) (lf 137997836943368))) (node (node (node (lf 4630618117) (lf 882783599270068238) (lf 4630618117) (lf 4630618117)) (lf 31338833174537) (lf 1663131) (lf 6641530507245635469328)) (node (lf 112710479093899) (lf 846777897163456660) (lf 3195139) (lf 8265105198911463276568)) (node (lf 86321931657363) (lf 15369609413) (lf 95668451541008) (lf 8264952087519248678956)) (node (lf 972878684850651272) (lf 5839151123) (lf 810740302842593320) (lf 16845684774))) (node (node (node (lf 1543626759) (lf 114360215797796) (lf 1543626759) (lf 1543626759)) (lf 828755251310133384) (lf 141302345490649) (lf 7822194185559232315408)) (node (lf 1140973575) (lf 1515577) (lf 3211577) (lf 8264952078723155656732)) (node (lf 6641530511650192507012) (lf 14564253833) (lf 756694357796782104) (lf 1008906383766847542)) (node (lf 990895282651873420) (lf 990910679573217428) (lf 1008913530458210348) (lf 137999850209318))) (node (node (node (lf 9739988966106397196292) (lf 114362497499206) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 846771849111306380) (lf 1990887) (lf 8264961079325340647440)) (node (lf 1187857) (lf 417819) (lf 3293529) (lf 918829992099020830)) (node (lf 100615582834823) (lf 44535388872717) (lf 756690503801831452) (lf 7896161338824648720460)) (node (lf 1368227) (lf 999917878962077846) (lf 1008913530995081268) (lf 90169080578056)))) (node (node (node (node (lf 1204359) (lf 90169349013516) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 5503533082) (lf 1008923970718318659)) (node (lf 1155085) (lf 3825639445) (lf 25099419702) (lf 8264916047727113371672)) (node (lf 7748434236364146507923) (lf 565315) (lf 3211639) (lf 7822230227550390878248)) (node (lf 396347555212083208) (lf 53331750395921) (lf 918821190502998046) (lf 1130517865075179532))) (node (node (node (lf 11074084997) (lf 101165002326036) (lf 11074084997) (lf 11074084997)) (lf 57728185999397) (lf 14832804045) (lf 8264843985735028801552)) (node (lf 95118293082253) (lf 3691405335) (lf 3293443) (lf 7526983236581629083676)) (node (lf 117108525670547) (lf 8412670172895966150788) (lf 918813493921603600) (lf 7896125292435443646508)) (node (lf 1286299) (lf 16309215443) (lf 954855485616750627) (lf 16845930564))) (node (node (node (lf 10134560903) (lf 101166210285606) (lf 10134560903) (lf 10134560903)) (lf 11611234443) (lf 141302345474257) (lf 819750799357165584)) (node (lf 87420906365067) (lf 3825639465) (lf 3227973) (lf 7896125283639350624284)) (node (lf 30238247673875) (lf 118761216065732) (lf 810731500307120152) (lf 963886880167477332)) (node (lf 105014031999119) (lf 1761367) (lf 116559910174755) (lf 140754334187576))) (node (node (node (lf 10268778631) (lf 14496366680) (lf 10268778631) (lf 10268778631)) (lf 1433773) (lf 15369543845) (lf 7896161305839299887120)) (node (lf 44531361882121) (lf 1548459) (lf 3228003) (lf 7527082316872943042590)) (node (lf 118208171532435) (lf 990906280989769924) (lf 810733699330375708) (lf 137998641618964)) (node (lf 29140078370853) (lf 53332287348761) (lf 1008906378532118582) (lf 9127657480))))) (node (node (node (node (node (lf 286725) (lf 738665112659066888) (lf 286725) (lf 286725)) (lf 125906229436549) (lf 14564384981) (lf 963882476215304227)) (node (node (lf 10268844169) (lf 1153012775078117412) (lf 10268844169) (lf 10268844169)) (lf 1384593) (lf 24160051240) (lf 7822122132363240767512)) (node (lf 79724190736521) (lf 1466539) (lf 3211625) (lf 8264961087021922041886)) (node (lf 118209782145159) (lf 990906280989720716) (lf 954870333855924252) (lf 9127026696))) (node (node (node (lf 1597579) (lf 17181016076) (lf 1597579) (lf 1597579)) (lf 8486285992611741450374) (lf 1810587) (lf 6641512492847125954576)) (node (lf 42333143965709) (lf 99517816152213) (lf 17181638840) (lf 963865987970154520)) (node (lf 29139004465171) (lf 1630403) (lf 116559171977283) (lf 8265096200508301541416)) (node (lf 119309428007061) (lf 14027432081) (lf 1008893184392323102) (lf 1130517865612050452))) (node (node (node (lf 11074183301) (lf 6789140490831622602772) (lf 11074183301) (lf 11074183301)) (lf 468405150323867656) (lf 15101321375) (lf 7822131135164449013776)) (node (lf 112711552966797) (lf 101717107859607) (lf 3326217) (lf 8264916049926136627228)) (node (lf 99516071190661) (lf 14430036103) (lf 963877532305375248) (lf 819754099905314868)) (node (lf 15944663597068) (lf 5973385285) (lf 1008913530189774888) (lf 16846028880))) (node (node (node (lf 13355835527) (lf 108863999754296) (lf 13355835527) (lf 13355835527)) (lf 3020251149) (lf 1153045214564909264) (lf 6715425569931664982032)) (node (lf 96217938911371) (lf 12416639157) (lf 3293511) (lf 6346436652957855711262)) (node (lf 84023517438318590189256710) (lf 118761216049288) (lf 954846689523949592) (lf 8265060178308352278580)) (node (lf 8191210140077751713934) (lf 5839151175) (lf 819754099167117364) (lf 138002668781648)))) (node (node (node (node (lf 77978150488493595035746308) (lf 747672311913824264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8412526040113556504708) (lf 14564384921) (lf 1008918473160097859)) (node (node (lf 1006739467) (lf 140748495061028) (lf 1006739467) (lf 1006739467)) (lf 12282405043) (lf 24428249132) (lf 7895918115857467949080)) (node (lf 114908697043081) (lf 12685058205) (lf 3178861) (lf 7896161313535881281566)) (node (lf 1253401) (lf 663567) (lf 1008892084880957468) (lf 1130504670667014152))) (node (node (node (lf 872488965) (lf 114358739402766) (lf 872488965) (lf 872488965)) (lf 31338833174565) (lf 1728715) (lf 8264825971336519286800)) (node (lf 86321394720907) (lf 846777897163571348) (lf 2105569) (lf 8264961083723387158552)) (node (lf 46732801155093) (lf 1459208065340948484) (lf 878288798419763216) (lf 954858790057574444)) (node (lf 972878684850667668) (lf 15101206673) (lf 774711497837576227) (lf 11006148635))) (node (node (node (lf 1543577607) (lf 17181098006) (lf 1543577607) (lf 1543577607)) (lf 12416524453) (lf 794712) (lf 8264898028930557345808)) (node (lf 7527046286980976582794) (lf 828762948696850582) (lf 3162407) (lf 954858788983832604)) (node (lf 117108525670533) (lf 14564253893) (lf 734172511369134104) (lf 1008905284255219764)) (node (lf 846763051944411276) (lf 119311307415701) (lf 1008900880973791267) (lf 2097307))) (node (node (node (lf 1122313) (lf 17181376568) (lf 1122313) (lf 1122313)) (lf 11611234445) (lf 1876163) (lf 8264952072126085890064)) (node (lf 783705509597364358) (lf 12416622745) (lf 3211609) (lf 7822194193255813709854)) (node (lf 87421443301511) (lf 1679437) (lf 1008913529116033048) (lf 8265060179407863906358)) (node (lf 352291) (lf 8191327264458147414166) (lf 954862082686738484) (lf 78074452492296)))) (node (node (node (node (lf 1335429) (lf 972852293282758664) (lf 1335429) (lf 1335429)) (lf 1324080283297005574) (lf 1843417) (lf 1008922871206674499)) (node (node (lf 13624254603) (lf 140748629278758) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 696373) (lf 8264898033328603856920)) (node (lf 3025491222364862709779) (lf 12819292319) (lf 3195253) (lf 8264916056523206393896)) (node (lf 48932092846101) (lf 6510223437) (lf 95668115103774) (lf 140754333794312))) (node (node (node (lf 4630683653) (lf 891790798524825614) (lf 4630683653) (lf 4630683653)) (lf 57728185999399) (lf 9224371956932425629850) (lf 7526974222785304559632)) (node (lf 112711552835723) (lf 1499191) (lf 3219847) (lf 6346391615862070296604)) (node (lf 99516071190675) (lf 13758931077) (lf 810737552788455440) (lf 7822239236948668891180)) (node (lf 237595) (lf 12470386349580669698066) (lf 819747502097350696) (lf 16845832248))) (node (node (node (lf 2617368583) (lf 118758262374436) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 141302345490641) (lf 7895981161854204739600)) (node (lf 2080514063) (lf 3825655861) (lf 3350935) (lf 7527091322972686172188)) (node (lf 7822122132367603810436) (lf 14564335813) (lf 774708756306296856) (lf 954875282866208844)) (node (lf 8117414155484147122316) (lf 972894631594852500) (lf 98967724777524) (lf 1130511270958104632))) (node (node (node (lf 9740061028098481635332) (lf 17181491270) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11745452175) (lf 1892515) (lf 7822338300747308433424)) (node (lf 9346855575561) (lf 3355787290) (lf 3318163) (lf 954858789118050334)) (node (lf 118207768879239) (lf 5436448781) (lf 774704902311346204) (lf 8265096220299510841420)) (node (lf 1400995) (lf 1777753) (lf 954863187500105782) (lf 91268592222216)))) (node (node (node (node (lf 1335431) (lf 91268860657676) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 1827037) (lf 5756068777307456864272)) (node (lf 24740957888523) (lf 3557072917) (lf 17248755897) (lf 810743600639279128)) (node (lf 1220629) (lf 581699) (lf 3252619) (lf 8264952085320225423400)) (node (lf 396347555212066824) (lf 15101206733) (lf 918841536971112478) (lf 1130511268139532302))) (node (node (node (lf 13221568645) (lf 107762072190996) (lf 13221568645) (lf 13221568645)) (lf 57727112224777) (lf 14832803997) (lf 6346391609265000529936)) (node (lf 112710479126669) (lf 3691307031) (lf 3318163) (lf 7822131141761518780444)) (node (lf 117110136283283) (lf 1630279) (lf 954842291477176336) (lf 8265060173910305767468)) (node (lf 1302683) (lf 14430134419) (lf 954855490918711336) (lf 13288128539))) (node (node (node (lf 11208302727) (lf 114360350015526) (lf 11208302727) (lf 11208302727)) (lf 11745452171) (lf 141302345441489) (lf 918829991159496720)) (node (lf 96216999387275) (lf 3825639449) (lf 3260741) (lf 8265060165114212745244)) (node (lf 47830433718291) (lf 972891882010476680) (lf 918823944382414872) (lf 1008922876441264212)) (node (lf 855771350710796430) (lf 5973401683) (lf 123156980039715) (lf 1130517868833275972))) (node (node (node (lf 84122371432581) (lf 2097256) (lf 84122371432581) (lf 84122371432581)) (lf 1433769) (lf 15503777959) (lf 8265096187314162008080)) (node (lf 9346788458504) (lf 2056381) (lf 3260771) (lf 7822230222052832739358)) (node (lf 118209782145171) (lf 8117504253868195217548) (lf 918823944650850332) (lf 1130480481410842632)) (node (lf 10773132748219717271556) (lf 53332287332377) (lf 1008913531129298998) (lf 17180983304))))) (node (node (node (node (node (lf 548869) (lf 1153011673687425032) (lf 548869) (lf 548869)) (lf 6641602578041397330052) (lf 119311441764505) (lf 963882476215304259)) (node (node (lf 11342585993) (lf 828752498369429540) (lf 11342585993) (lf 11342585993)) (lf 95669055717520) (lf 24160051240) (lf 8264843990133075312664)) (node (lf 9731956877) (lf 2056371) (lf 3260777) (lf 7822338308443889827870)) (node (lf 7895918115861830975622) (lf 663627) (lf 963856087936163868) (lf 10402988040))) (node (node (node (lf 1335443) (lf 90169483231246) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 1827027) (lf 7526956208386795044880)) (node (lf 42334217707533) (lf 101716973625493) (lf 17181638840) (lf 1008901984243941400)) (node (lf 29139004497941) (lf 1663171) (lf 684626312694005776) (lf 8265105207707556298792)) (node (lf 119309428007049) (lf 1843409) (lf 1008895937332641822) (lf 1130522263658627092))) (node (node (node (lf 13221666949) (lf 7969930269934786052116) (lf 13221666949) (lf 13221666949)) (lf 11342766245) (lf 14967038111) (lf 8264852992934283558928)) (node (lf 6346382602072256233604) (lf 7010591510958326464662) (lf 3162391) (lf 810743600907714588)) (node (lf 117108257235077) (lf 15503777927) (lf 1008885487810928656) (lf 918833291707646004)) (node (lf 1946370068) (lf 48933972254741) (lf 95669055676460) (lf 14496235547))) (node (node (node (lf 11208417415) (lf 114361557975096) (lf 11208417415) (lf 11208417415)) (lf 3020201997) (lf 1153045214430691536) (lf 7527082309176361648144)) (node (lf 96217938911367) (lf 12416639145) (lf 3293523) (lf 7822176178857304195102)) (node (lf 87421443301523) (lf 630859) (lf 963853888912908312) (lf 8265096207105371308084)) (node (lf 1335331) (lf 5839151127) (lf 918833290969448500) (lf 138003205652568)))) (node (node (node (node (lf 1106053) (lf 1153012773199069192) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1777877) (lf 1008918479804039244)) (node (node (lf 2885787659) (lf 828753597881057318) (lf 2885787659) (lf 2885787659)) (lf 12148170899) (lf 2105553) (lf 8264852997332330070040)) (node (lf 14026940553) (lf 12684992669) (lf 3195245) (lf 8265096195010743402526)) (node (lf 48929945346069) (lf 614415) (lf 1008913529384468508) (lf 1130511267736879112))) (node (node (node (lf 4630585349) (lf 9530310670) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 2056403) (lf 5829873768000938803216)) (node (lf 112709673787531) (lf 828761849185206420) (lf 3162371) (lf 8265060162915189489688)) (node (lf 29139004465157) (lf 1459212463387459588) (lf 756694357259911184) (lf 1008901985586118700)) (node (lf 7969822186296669536392) (lf 1728595) (lf 774711505823563816) (lf 11007123492))) (node (node (node (lf 2617319431) (lf 91270471270436) (lf 2617319431) (lf 2617319431)) (lf 11342749833) (lf 794704) (lf 6641602564839673528336)) (node (lf 7527046286980976582788) (lf 855785096552431766) (lf 3309863) (lf 963865988238589980)) (node (lf 117110136348821) (lf 13356277897) (lf 702645109250031640) (lf 918834391219273782)) (node (lf 990878240020267148) (lf 990910679573217476) (lf 1008900885470511148) (lf 2097403))) (node (node (node (lf 13745036271623) (lf 114362363281476) (lf 13745036271623) (lf 13745036271623)) (lf 11611185293) (lf 1876131) (lf 7527091316375616405520)) (node (lf 783713206245908618) (lf 12416524441) (lf 3227993) (lf 8264916051025648255006)) (node (lf 100615985504407) (lf 5167996941) (lf 734173611149213724) (lf 7896161326730020814902)) (node (lf 417827) (lf 999917878962176150) (lf 1008905283517022260) (lf 639585920856735752)))) (node (node (node (node (lf 1597573) (lf 140746616012808) (lf 1597573) (lf 1597573)) (lf 10846928731713944436742) (lf 15101272217) (lf 1008922877850550356)) (node (node (lf 13624270987) (lf 140749837238328) (lf 13624270987) (lf 13624270987)) (lf 3557187605) (lf 24965185588) (lf 783720903363362840)) (node (lf 10134659219) (lf 12819226783) (lf 3277173) (lf 810743601713020968)) (node (lf 252215324504653832) (lf 5436448785) (lf 95668451655710) (lf 1130485979237498892))) (node (node (node (lf 9463472261) (lf 90169885884436) (lf 9463472261) (lf 9463472261)) (lf 57727112241161) (lf 15101305037) (lf 7822122127965194256400)) (node (lf 86321394720901) (lf 3825655847) (lf 3227907) (lf 783713207050289180)) (node (lf 117108257235091) (lf 14295801989) (lf 918813493921341456) (lf 8264961094718503436332)) (node (lf 253979) (lf 14430150867) (lf 918826688060915747) (lf 13153894427))) (node (node (node (lf 4764917767) (lf 11006705700) (lf 4764917767) (lf 4764917767)) (lf 1342096881098178570) (lf 123709890961617) (lf 8264916043329066860560)) (node (lf 2080497675) (lf 3825655849) (lf 3178821) (lf 7822239228152575868956)) (node (lf 7822230218758660702340) (lf 14564237449) (lf 774702703288090648) (lf 963882482120966220)) (node (lf 2080587798) (lf 990909030104334484) (lf 112161863598115) (lf 1130517868027969592))) (node (node (node (lf 84122371432583) (lf 13959495760) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 1990819) (lf 7896125277042280857616)) (node (lf 44531361898509) (lf 1564861) (lf 3162467) (lf 963865988372807710)) (node (lf 118209782161559) (lf 5167947789) (lf 95668451639324) (lf 8265105227498765598796)) (node (lf 1466531) (lf 53332287348821) (lf 954863182198366262) (lf 101164197019656)))) (node (node (node (node (lf 1597575) (lf 101164465455116) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 1810643) (lf 5829855753602429288464)) (node (lf 24740152582149) (lf 252230719546621972) (lf 2097368) (lf 819750799894036504)) (node (lf 15944596496403) (lf 614467) (lf 3277175) (lf 8264961092519480180776)) (node (lf 84122774184073) (lf 1712333) (lf 954849988058570782) (lf 1130485979774369812))) (node (node (node (lf 10000375941) (lf 114359142055956) (lf 10000375941) (lf 10000375941)) (lf 57728185999369) (lf 14832738461) (lf 783713206244982800)) (node (lf 95118293049477) (lf 252231819058266134) (lf 3326211) (lf 8264852999531353325596)) (node (lf 86321931657349) (lf 5839052807) (lf 954852740864573456) (lf 7896161321232462676012)) (node (lf 1269907) (lf 1744981) (lf 963862690173468712) (lf 16845946950))) (node (node (node (lf 13355786375) (lf 118758396592166) (lf 13355786375) (lf 13355786375)) (lf 15772016811) (lf 9445746397716005191888) (lf 954858788178526224)) (node (lf 87420906365063) (lf 3825541145) (lf 3293509) (lf 7896161312436369653788)) (node (lf 30238650343447) (lf 114362498449544) (lf 918817891968114712) (lf 1008923975952891990)) (node (lf 999886538786652302) (lf 5973401671) (lf 123156980588640) (lf 1130522266879852612))) (node (node (node (lf 9731907717) (lf 6789149506826970382372) (lf 9731907717) (lf 9731907717)) (lf 1433745) (lf 2949225) (lf 8265105194513416765456)) (node (lf 43981606076428) (lf 1564851) (lf 3309923) (lf 8264952079822667284510)) (node (lf 100615985488007) (lf 936861435992506508) (lf 918820090991370268) (lf 1130481580922486792)) (node (lf 10773132750418740527108) (lf 1549287205854937112) (lf 954875282128011340) (lf 6125057697579801018376))))) (node (node (node (node (node (lf 548871) (lf 6789149491433807593480) (lf 548871) (lf 548871)) (lf 8412490009117514285188) (lf 15101272279) (lf 1008918473160097827)) (node (node (lf 11342651529) (lf 1153022670682914852) (lf 11342651529) (lf 11342651529)) (lf 3691421747) (lf 137454725709994) (lf 783713206781853720)) (node (lf 9731956873) (lf 9224227824150015983770) (lf 3309929) (lf 7896125284738862252062)) (node (lf 7896026202252887867526) (lf 5436432399) (lf 963877533110681628) (lf 16845438984))) (node (node (node (lf 1597587) (lf 91268994875406) (lf 1597587) (lf 1597587)) (lf 8486322024707295297670) (lf 1827019) (lf 7822104113566684741648)) (node (lf 24740957888517) (lf 103915996881045) (lf 2056435) (lf 8264952076524132401176)) (node (lf 46731190542357) (lf 1728707) (lf 734172510832263184) (lf 810743601981456428)) (node (lf 828746454143238280) (lf 15101206673) (lf 1008893184392585246) (lf 1130511268676403222))) (node (node (node (lf 13221798021) (lf 90170020102166) (lf 13221798021) (lf 13221798021)) (lf 12416524455) (lf 1843297) (lf 783718703803203600)) (node (lf 7526974222789667537028) (lf 855785096552530086) (lf 3195173) (lf 819750800162471964)) (node (lf 117110136316053) (lf 1035945575395639430) (lf 1008885487811190800) (lf 954862088726675508)) (node (lf 1946370060) (lf 5973385237) (lf 954857684640227372) (lf 851995))) (node (node (node (lf 13355901063) (lf 118759604551736) (lf 13355901063) (lf 13355901063)) (lf 24741830492172) (lf 23757078562) (lf 7822230214356251344912)) (node (lf 6420178585566483398790) (lf 12416639129) (lf 3342675) (lf 8264898036627138740254)) (node (lf 100615582834835) (lf 15772262603) (lf 1008895936929988632) (lf 8265105214304626065460)) (node (lf 303139) (lf 5839052823) (lf 918833285130903604) (lf 17181925480)))) (node (node (node (node (lf 1138821) (lf 828737105206640648) (lf 1138821) (lf 1138821)) (lf 30239321546759) (lf 14564368537) (lf 963886874261880899)) (node (node (lf 2885804043) (lf 1153022670817132582) (lf 2885804043) (lf 2885804043)) (lf 16308936883) (lf 2097360) (lf 7822176175558769311768)) (node (lf 936828446616682632) (lf 103915929829532) (lf 3244397) (lf 8265105202209998159902)) (node (lf 48929945346057) (lf 43985431740430) (lf 774708756708950046) (lf 1130517864806744072))) (node (node (node (lf 1409392645) (lf 17181032462) (lf 1409392645) (lf 1409392645)) (lf 57727112241189) (lf 2056395) (lf 783712106733338640)) (node (lf 95118293049483) (lf 846776247694688404) (lf 3187075) (lf 8265096191712208519192)) (node (lf 46732801187861) (lf 14295867589) (lf 774708755769425936) (lf 7527082324569524437036)) (node (lf 972878684850667656) (lf 5839167571) (lf 95668787241000) (lf 16845668388))) (node (node (node (lf 4764803079) (lf 101166076067876) (lf 4764803079) (lf 4764803079)) (lf 12416524425) (lf 123710025179345) (lf 7527046280379342618640)) (node (lf 1171471) (lf 855784546461073558) (lf 3244331) (lf 1008901984512376860)) (node (lf 117110136283269) (lf 14564335815) (lf 711652308504789016) (lf 954863188238303286)) (node (lf 990895282651873428) (lf 8117540287063797563540) (lf 1008900880973979692) (lf 1130511269750145062))) (node (node (node (lf 22541666230281) (lf 17181474884) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 1925351) (lf 7822239221555506102288)) (node (lf 783713206245908614) (lf 833265998702641304) (lf 3277145) (lf 810743601041932318)) (node (lf 118208171548823) (lf 5436448837) (lf 756694358065217564) (lf 8265096208204882935862)) (node (lf 1351843) (lf 972895731106496662) (lf 1008905279020490804) (lf 81372987424776)))) (node (node (node (node (lf 1138823) (lf 78074720927756) (lf 1138823) (lf 1138823)) (lf 1324087979878400006) (lf 1777817) (lf 1008923970718318627)) (node (lf 7453250302387237781643) (lf 3825639461) (lf 712759) (lf 7822194189957278826520)) (node (lf 14161207443) (lf 105015575691422) (lf 3309941) (lf 1008901985317683240)) (node (lf 396347555212083220) (lf 6510223377) (lf 810734798842003486) (lf 1130511268005314572))) (node (node (node (lf 10000343173) (lf 91269397528596) (lf 10000343173) (lf 10000343173)) (lf 31338833158153) (lf 15101304989) (lf 7895909104260166680592)) (node (lf 112709673787525) (lf 3825655831) (lf 3285391) (lf 6641539521041959993372)) (node (lf 99516339626131) (lf 117111747289221) (lf 918823943845543952) (lf 7822338316140471222316)) (node (lf 221203) (lf 14295916691) (lf 918826693899681832) (lf 13154607172))) (node (node (node (lf 9597689991) (lf 17181212708) (lf 9597689991) (lf 9597689991)) (lf 11745468587) (lf 141302345474265) (lf 810743600102408208)) (node (lf 2080497671) (lf 3825655833) (lf 3195205) (lf 8264961085922410414108)) (node (lf 1237015) (lf 14564335753) (lf 810737553325326360) (lf 1008918478394753100)) (node (lf 2080587790) (lf 990910679573102740) (lf 112161864310860) (lf 140749836845083))) (node (node (node (lf 9731907719) (lf 17181573200) (lf 9731907719) (lf 9731907719)) (lf 855780147877691534) (lf 8929278100447367282850) (lf 8265060158517142978576)) (node (lf 44531361898505) (lf 1548467) (lf 3195235) (lf 1008901984646594590)) (node (lf 100615985488019) (lf 360330306353922060) (lf 810737553593761820) (lf 8265105231896812109908)) (node (lf 1351717) (lf 48934106603545) (lf 1008906383028650038) (lf 114358336749576)))) (node (node (node (node (lf 1204363) (lf 114358605185036) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 1810635) (lf 6346364587667236257808)) (node (lf 42332338626565) (lf 101716973740197) (lf 2097336) (lf 918829991696367640)) (node (lf 29138736029715) (lf 680003) (lf 3187075) (lf 8265060171711282511912)) (node (lf 101715094462601) (lf 14027432081) (lf 954849988058832926) (lf 9932333076))) (node (node (node (lf 11074117765) (lf 9932963860) (lf 11074117765) (lf 11074117765)) (lf 252224121671548936) (lf 1008927826794610844) (lf 6641539514444890226704)) (node (lf 112710479093893) (lf 101717107957927) (lf 3350935) (lf 8264898035527627112476)) (node (lf 99516339658901) (lf 1468220762288046086) (lf 954870333050617872) (lf 8265096202707324796972)) (node (lf 1269899) (lf 5973385299) (lf 1008898681950502947) (lf 13959299099))) (node (node (node (lf 10134610055) (lf 11140923430) (lf 10134610055) (lf 10134610055)) (lf 8633859947400709554314) (lf 1013431976714764496) (lf 963865987433283600)) (node (lf 96216999387271) (lf 11511025036863824265240) (lf 3162439) (lf 8265096193911231774748)) (node (lf 47830836387863) (lf 118760544960648) (lf 918841536568459288) (lf 8264961099116549947444)) (node (lf 999903581552459926) (lf 48934106488855) (lf 123156980039747) (lf 138001863475268))) (node (node (node (lf 10268778629) (lf 7969741127546529169444) (lf 10268778629) (lf 10268778629)) (lf 1417385) (lf 24160051240) (lf 6346382606463792283672)) (node (lf 43981606076424) (lf 1564843) (lf 3342691) (lf 7527091324072197799966)) (node (lf 118208171532423) (lf 990906280989769868) (lf 954852741669879836) (lf 1130484879457419272)) (node (lf 99517413499013) (lf 1549291054346977304) (lf 954875276826345539) (lf 6789140484234552836104))))))
set_option maxRecDepth 524288 in
private def p14973 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10c40dc8423037e032c062804106f1082610482a507a1237617182aa8a87150c1fa853e867f011446e404f809e0cfa478c32106460d7a1bac37506550216042835c896f0f7425b88f092fb02a40e343eb864e0c8c1f54433888a06041f6409588760254048843305f607424bdc14f07a525e61ce833306c505fe0bc817f005125de0d9841892eb0c84192837892e701bc0804971862611140c081de92df0c4c0b681da92db11140b781dc92d711140b781de92d30c4c0be81da92cf02fc0e949658856109c1f64963880a25724b0c13f0559257e0a0820a92ab0c2c4aa43af875e10624aec141079d256e05d81cc848f091c13b4959895611824abc3bb0231255609f81ca92a7046c15549518436235a4a7c4b909cd0eae20a83aa929b0a2c155494b884e0dfa4a4c1570595086610c82c4928f0f44215837e875712ac1d54943861a250a4a2c3b70231250e21b893092830ed41f5493f8172072a1d5c3ab08c524f60a382aa9277049444d4939876a0f3249bc099038524d60a6889c926702a409781c2926302e40e8492f8086081216fc157059107ee0fd829705bd229e02f88a6925b0f24196492b88f2011c19c4929822a0a940aa4927854a08220fdc29703f524961b3848689930a2c16442df89920b7a491c269060d248614583110591247e20d83ec923b05a408c491b88f2082248cc479040d0f7e47e83df096f12dc270491780b2067c044491580720812263c4c703f5244e09f830b122310f444e4383846a084a1bec37d083e0e0a47ec05511f9097612e8476921f105c044490d86de0caa485c2f903a12426412838b10a1241e281847c920700d448141938326214a480c13b02310dc6018837091ef0bd416748b3851a0462454c2910231147e21e81cc8a3b0f3c215837a8a370b9c16545118a0211f227fc369012d0dc61b8832a89fb02ac01444fb886e0732279c1b91151093e01a824e89a7015c48043e786360f9a0ebc1b503ad07f621e88b283cf079c0fe41fb83ce07ea0e3c1b3038d070e0d981c286530c64194421783d2085a19fc31b067d084e0f48212842307a410841e1862a078225ec4d3097912d627984b4897313cc25c44f189e613c227cc5110a39095628d8254895b147c256446789fe119a273c4fd08cd139627d8466899f13e423343b389ce0eca25ac4e5076509562678254801712d400544ad895a002a25cc4b9001512f625e800a841706e447b41bd83de082a066c1bb019904660de81188923129c248425f83e6097a0e5c1b9039507360dc81cc83a706e40e9420983de0822103c1ef040d08860f8822086730c8419c44878952121a102c1ef040907760dd81dc83c706ec0f141db8376076a113c069044d24160b28028849f093c481c10901110f1621d8154842b07a410a424989ba0f12111c05b03e2092413a82229203093c083808891d701741a343c580660f1215fc2bf060d137647584dc8c3b09f430e48b583e20b9c45a48db887a236a1e2c319078923f618d88fc917301a445c432d86320cb247fc2b3093114260f8850891fb0f7c19f4509858622d2049c0930865130e28484c28a4310e41e8450d8a42143247dc3c9092923e60f888b487af00dc04443d387a610741eb48f788760732262c51f098913de29084f708cd08960f88224897712ec26e48c783d2013446348f5863200b419648f384ba0c1a478c31b07ba0cfa477c50708f9138e27188eb91d611f2476c42706f123ae279850687e30ba414243ef87de10941f84517808a069a260c3b507d90f161e2832c87cf0f9c19f42cd89e61302165c2cb05fa0b32241c0350206232a10ac2150563145c24142ad85620bdc15648b580d222d2474c16f088a0fb2473c14108760f42472c0350112005c06448e391c6239442a823710d1239611d823d109d238e3fc87f504721fc2470c857053621023f7c7ef05361fc246fc1ef007e081246ec11502a123561d2841311a9236e00f80b11151082e23c820a91b3024406248d786220b1246ac4ab08c5234e05286da8a13134c28448d1822a0552467c14d0555233604880ea9197024406444658272232a231c4650836118a465c43b113907460dc81d08a27148428948c983e6096401448c7856a0852462c01b08ed1456288851491870a2c183451781de140226fc51f09bd0cae18c832a89df04540a940cd82de11140f140cb8196003c06644cb8626132a0eac439065e0dea0aec1b502ba07520efc1bb03bd12ce0d981c588960f1c0e244b1801612cc25844eb800e000427544d185160b1a264c4c709a112de25b84ef07f912ee25d8516898f148426344bf897e132204bc1bf012d13ae1fe84eb0659230628884ee917f0c340e748bd829604e401448bb826a051401441cf8876073a1a3c323068d22e6191847b068d089e0f8847b044d22de1da83d4912f105c44b450f8a36143a26bc52109ad22d623d822489d7135c29084ea914310f445048b3817e0742458c1f303ea0c1a0f0c0e503c122be1928327086522b608d83d091570c2c09f889c915307440e6830b02a913d60a381b0899706ec0b681de81df147c26540ed81da005c07744af895e13d423348a7822a00a2452c1bb03c1228e1da83d0914306e4061830d03a1227e0d980a1038d073e0dc8141039d22760dc81ce913706cc0e24899836a075244bc0870361) (q (ReplayFast.packedGroup 6 0xdae07880130ace22c42e0808905ba01bc3c54273846620320ccc315061609cc1b5412982020e2c07d41218242125c3ba812902ae06540cc840908cd0dae1b5830682b326cc03786ac825318240f3840907d504860f3856b0ace1ab424b843d0c1a0484358409f83ce01242e885cd0d32125c3a0809f0e7610f4306812187ce25444c6817e813f01242e585cf06160e5408080ff0132027c04580d109ce04a425c815902421cfa4c6c25b016213fa4bfc91906f9254618580cf138203ec09b897e87d70c54185844507d60fb40f1841d077626321f3c315088a078c07280e30c1a0dac014813712ad05f60be895086d70a3418281f506d618341f389c08407052410182ac91e7105c1b044a9895223ca4fac3b5080227ce21c832f079927c60be8177005127be44d898f02361cfc4d6c43911450ae615c8898894f129c4d647f9807a00fc15647f38ff21fcc11787f09017202c36180a30e75278e007808893ab1a1403786be83cf079c17480f100920a124b3c841006a005c06248d38d3201bc38948cf8d5601bc38e480b8142234a306c43d0616259a1b3c999061606e421e891303fa236c1b3896283ef0c4c0fb43e7837222bc21e860c843310ec4f141e79016275418580490bba178439683e70516278424482ab0eae052409b843d03ce1c5c10c802901620da41ce837e87cf03c44ea80490e5a202c24487570ea2125c3ae89e1037211141f387510092275424f880b0e5a17742f084890eae125c3ae844513c21a9416b830b03720bf446782ab029204dc46d817f005212340ee80631397272c432415981a203cc25c8159032927661858709087a074404c89d893db0c2c0a482ad007e072a4f5c067030d0866189821893c70534451425f84be0c1a4eac04913a9202e4cd86f684cf202c13349d993c6099a451c4031145202e08d89d8900f10e41bc4181888a06040f147fd900e1ff411c880a939b06c40d3840b0311272e1c48862935308bc42c49a5802a009c0a943b9884e02bc04b428f87720a3a005c2550015268620583ee80bf077c02f88a492930c240a480bd039521ce0448841006e072a425c42503bd210601a808885470a8c183482f8472217a25fc239109912c602c8186844b016c112421982fa0862233c4b1078e1dca121c3f30335012613c8048848315ac16e85c283ef0604164404984fe0c244f080490e2e079e171828b0d4a01bc16e82a9055607dc08d823f032a08344a4412988762682024c04913c227a438b86a500de098414985db0bbe1d4424b875d081212c43ad84670482144425f82bb0486079c094819484830904288c4af0a2112c61da892c8443089c110806507dd012613c89eb05c627ac4e580f113c209fc35289a900de1fec43d89a510c207a4117885708fa0a940ff826d0a06210426989170112208c417884b00920174017808b10e6044418d84b093531afc38e89a9131e125c39184030e49272e4f589e10936123435286cf038e226c4c780990236273424b875d139627b43ad49cd939a1dbc4a3c439128d26a635f871d1352226c4c7849702361c8c39289ed8872228a4f5c9eb05160c244a986ce93d7278413f826113d221a423e85030a1a122c1b589ca93d327a416e82d70e3927a635582d50d25279e34286bf13ce01bc3fa49e78d0a0b5c36b49e592320ab20a3c1470559278e0fb82a893c30bac4df49df80ae017c0d449dd82e6276e1a183ee85bf0b7c44c49d983ee0ab24dec1f51379252e20d894a920b05ac48249bb818626ea4ebc6ed113e1af24eac72d113e1b3a4e7c9cf0e69274e0b2894493a310141da88e6938303944e049678292259a4e7c89f0dad273636b89830ed5272e36789830ead272609b8149005126de38189b703ad271e197837c919f0c2c46749c586d2248a4e1c30305f20aa24e0c0e3005112460998028851f0a3c24844bb897600ca4dfc417094126f61468028932f10e4197899707990f9e18583e711b6248a4ddc43d03a525fe04c81d290b710f418583e703fa22740f088db06cf04dc014425f86ce0da412f4431884610c44bf837e905b21d4428822f10b5209e4138825045e20b24dcc04106c50976458825d060d26de0698702936b074444e803d119526ce38989b189121c7a4d7c23b10a126b6147830693570c84191835893531c7c4c186be9247077c452805f01d50a7e184829f1245269e00f818691d70d8c4758358934b016c11049a3865e0de24d0c14d03a5264e21d8992933f10344b9499d82360f4a4aec40f12b9266e06981d693330c2c1f3416182c222624cbc42b06f126560a383d2931b033c07180e501f600a404c814903a525ce19783d2843b11dc10e82c692c70c2c44e4935814a25ca04ac1b90129236e00788da925b10ec4c644b5876a258a1d9c31f096906de18f83b2822706dc089425583d60952019c033125924c6186893087cf10ec49a405580aa0f9a0fec1b903f907860dd81e09233011c48c41bd808e06f24c9c89d03a2024445e49918296074a46ec28b029a23724a9c9531135263e093889a88bb10d41d0845c931b05341e8498b817225524c4c0bb12bd057e0af8898930f05b418982c4930b10f40e849838146071a1c1c04d0705045602c8115033a061a47dc32f06c5084e1588212918b007446244bb897623ea4c0c19d0111117e209845e92ff) (ReplayFast.packedGroup 6 0x13c3d882330f65013e01c802b01de0894122810d009e09243ce4245807203bc0d1422583461e9a108c48d0939015601580ef00b6015447e84e109f208441e183c70f42126415982b7044a1f4c2348042842300e4077824507bd0156015805b007203bc02a81a30f4e0f0c108824583160ea4044421187ba13ac25b41a3821a245a02ac02b07e61282027c039054a0684019c19902a900ae19d824b00561f9423f835e8057092c18d8357065a00ac3c8847d0a06140426b84df006601543bf8781034608441de82448057092c19680ef009e0a940d1892f0f9211f4281850109ae137c47a8055077a0844015826d0f29013e125832d009e126c3f3404f805a11f4281850109ae137c195804f06ca0f8c019877908310cb624d87e0848b11f428184d7048a0cb2125c8c70f9211242df823d06ae092a2dfc48d0fb111263e683910636116c240850301de13dc22485be88ff00e43ee8421085a0f3423e85030a02135c26f803300aa1e943d482a51121010e0218926856b10bc210837885630a0448c424d81de10bc210888d06fd092e2468792848b000c27b40ef848a092c0774211808624a2077c7c90f66093411482b10f120ad423f82290a0203bc10848db807e09b408288ca918f123425242b184521ecc3d882b1118d00ae015837491230674468432987860dbc19444e389c623f224cc3dd093108ee3f9823b046a21322d9c39708990b4e2d982d30b612236136891890b3213c42c822d0fe922261fa844a910b07e442848818876257243fc1b911b521f609a89d290eb0c2c46e414785d6051a3f5c1330fd5201e1e58806905710ac20f83d0902f04fc0d84813803e0044064428d876e0a32407c9c91139202643a89af0fed200e3fc88ca8fd70eec3f547ff861626f415582a903de27223fec157113109460f781f104a11ace05186b2816f02dc014428d851a24023f5c28d123905660ac884e892300f424840f78fd603dc40f80f30fed03de07a80f70fd11fae415881701f21faa35cc0a501421ae211bc23710061ffc117823b0ff9200e11b823d04661ff23ffc7ff046a21f211bc803101208ac11b87fc90132234116880e900722144408231100520064098801045e08ec4044801900208d443f48139112204c1168890938f02ec4c249c5883a04624d3c017134d26ee21d8930936f246446f837c9367104445d81b0896b10ec25a49a9887607421e7c43b079d264605e813d0395254602b89e301d1246e0cc84b091f700e40444869887a04f443448d382e6015c0d741a7806a069a467c30d1375231621d830d017a2642435c445098121a605f81cc90cb05b40d5485b884e2712007c00f003e0552406c29b1135039e010801b01cd202e00f801901d51e2e14382d305791c3e20688fa8d7f226c342c11b1145169622285a48bf70a4416445a5880613022b3c2e5058d119e13182f283030c4c0c0424380d6090a1c1c16d05910dae1ce89c686cf0a6444d421f825e226a0fec03702a1079e023891a8333004400c808882b326a44344129864e0c841e64121843e231204fc017001a0322024c36b05c6159c07881e703fa1694185846706d60ba4129809f091201242fb85fb119e1dac1b387fb070612341c587f680930dac174830b03fa125c024841b088a0744392809900de04a2024c09f00920dac174848903fa079c0f0812100de05642e08684824307f40f38315114a03c4185836b05d2094c16881bb0f0e066409045678b4a119c04f81fd0376079c2b585670d561224356885b088a182624b86b08b4b01241b582e908ce027c0f381fd062a12244e7889f092e16242c689d50db61b8422288a503be04a406780e302fe026407f839106660df2233c2eb06d5027e1b582e300921cd44f0869903fa0dac16882e911a6125c04f81290e821b0c4f7880a84a70c5412943e788720e0421583d487070c5400680e503b6245c3f5436b83ce0e0c14581fd02fa0c540dd804901e227841f385a5061609ec439836b0912119c30487f502b201bc342c5c306cd1826024824105ba0d9c4d945a587ce27840f38383051607f40be804901e21a1413d860905ba01bc2d24609913e1afa1f3c9e103fa0e0c4b881e70c120c2c4cc827b07cd1826024869903ce0e0c14581fd02fa03c413d871311a60b742d2c7f50f1621ac4208089007612341be438383ce09ec1c144678ad60d9c356438393c2079c0fe804901e227a42d28467061621ac246886510d211f428080ef071620a4072827510e621641c187f488cf01244f481fd03ce03c43c5839d10ca119c41480e5113e279c2e5c967011216a601d837c8b4b173c2e586088b47105c1b1425390e6039402c81da83fb07f417189e103ce09ec0f381fd06220a2c02485a303720c2c2d286ed0d1a1b9c16e84890f660c1c12989d88b4b079c188828b05bd168e16f89d683fb26dc2d182d1101a254417489f713320c2c0dc899b0b52169434686e700de122438481fd087a236c24b889d0e1e046c09b8195033600a40ab83f313b527de024899b0dd9254617585a2901b01244cd89d68d0b227c342478b81e2032c405881c8b4727844cd87030b4e168c34682d70c13144443445d189ee140a233c0f101ea03dc40e89670fe90196032827687d7105c0d543e785c60a2c02486990e26234c3a0873f05ba0fdc155811b0335))) (q (ReplayFast.packedGroup 6 0xd460f881ef0fe50d3e2d680a10add0cfe2a580a10aa50ca600b800d06510cb614582e105550cae18a80e103b50ca6221824b01ba0772193c8a500be090a192c3bb02f20fb200fc01f00320afa191c2eb03550c8608d889a80ff0f4419f83cc80f322b444d403d80fe01e40144015812200f400a4305914a0bee17a81d0843b11bc171828b08e211a410e407380e6130c2404015802a229a160c015101d0afe00a87fe856f00544de42b5802a26ca14cc0150921097600a89c8849b00544f8424b802a2412124c0151381091600a825c848700544c9421d802a08720bfc01502fd090600a88ba844b005445e4223802a2322109c01508ed00a600a8028816f0b8c268405380a6084a056c015015a02da108c015016a13f2103c20704221c8c1fc872084230fec1fb8724840f1a3c34983f50d210816170892083cf0c4c0b682e10991066e070896e802b0054225804f033501ae0358856834708cc42a410b882a042a00ac8d50029009e070802683370fcc4d540ef87f2112a042c3930899008e189816d099100762088994802b008c0f3854901de170c2b5806f003a005404481a305b202140cd83f311e1079e0f380230ad60214191832107520d74121835883cf03bc011824081df09ec2f0408581de008c2b581e70876185409581a306460c841d4835d010a08420f3c0230ad6046c10381e681df163401180ef081a0812108c11b004615ac30a812b0be20c2c00e89030395081e08d840d040d079e30a812b03cd082621e80bb03a5081e1908327079d0816011811b06420f4c07741e792c617c20e0c43d12b5008e20b802281df1854093856a80d71fec1168860809f0e442264023809e042c1908327004601ac2f8888109261852035c0ef0899008e011810b06460c842c681c10899013e027802302160c84035858d0b0e112c1fa89950b0507061c8835880d7013c1758327125a01ac00a896108d60824103898b027e233c190844b089a00ac2a183990c0101ae149810b00d6068a027c04f0046042c19083270b1a220430a84930be2068c175806b8106205a027c323064a0c84193844d07220fa447483ef0836055c1bc8899009e01aa094c2eb094104361cc844c821712ac1d28462818f0c544b5406988362272027c3230642105c041835e808f102c4744027862a2292011c10d008e04a408580230c2a087c1e181a300d2013c30a81c10646009c00a832106b6020c2b58153024e2112034c10b0252008c08681c1009e01a441e8417134901a630a8127082e15aa027c1290046042c30a821f0752068a011c10d0046013c3e087c3040a21da011c02306460c841d383588047011c03480150382008c0f380c702160434300853f01460e9440f410b8642042a094c10d0899011e190810b02520434023844d0c2908261918321010e0d7a094c223073a0ef40868047038210fc2268223021a011c10483a90346087c094861482171034085408586460c8404240478422011c190845308b21ee43db88ae84470434108c32110d9079e1cd81e68413104c20b840d0ad6263c30a420588ae1144457410d821a0e4419081c701320df40778205131e105c2af4205881a18020f4c3f30895079e21a89748347152402485f0821b0dcc0e3410b933a226a077c391135501ae29583990b3501a61e4889a809f116c3e5845b089e11543e688ae808f0c844374043806a26e201cc2c1057d00b6221846080570f1c1e1883a800700b43e180ef000600ac01c84790086108421683d1073a24aa01cc8c700571f2423e803901de000c0f382930a06144c24a83bd005500e61a9800280630b8c250402d80060e44126892b081a12840018479008e03bc210842d041100ae126892a800700c41c8802b00d6013c001847b00d20d1c2048362800700ac01880030fbe1f44016836f03d20cac26a87df063212ba001c02b000601343e7402b80561ef401880390f221e34085877b09ba0dc2085c03107220ad446d838b0ef900e6085805d007200c41c882b501de0434234835103461f7423e85030a0a2304102808903160e2c3cd822311b61f3c3cb81e906e60d1c1ec83ff09ee0e5c29c4205820e0e2c3cd41a38216000e018831908fa140c26b84f700062432086c10b007203bc103826d007203bc10382610062068c3cb83730219068e01c80ef040e0984018836f021b122c286890682170d4401887df06de00e407787e507860ca426c84db0a1e14542458261040a0a4c24a405580b22602026c235009a084a018c031009e0d3c108404f80561ef2018c04f0fb61f8c23e850309ae00c4085404f8fc6013c3cc87db09ba00c2027c7db01de237c149804f054a12ec3d1404f8fc603bc3ed8319056a013c240850100aa16ac2574055891216d4257404f81de237c17d83050faa0aac11e878f00aa0424027410b84da1e62015c38900561f0a02ac26d02122392027c13f019500c6018837480571f24027802b07e60cec210842d079a0434240850109be23f43d3810b078e1e8402a835e82170fcc2168421079a03bc17d830506be00e402a87a10346042c3e9410d80560f0c3e4802b07e610b421083cd009e03bc2dc831b0ba21202085c2ab05321c62027c02b07e60cec1af804f0f91015602c803901de0bec210819d11f613bc08581d0809f00ac271805500560fcc2168421079a) (q (ReplayFast.packedGroup 6 0x55405789a882230c340e8402d882a00b2081c103108100060008110802b000400a41f580020ca201ec001007907ce000821c83e3000419341ef80020842056c00101590676000819c83cb000415a41a580020a620cac00104b90616000824c82ff0004125415380020922083c001048503ee000817e81e7000412040e980020892043c001042500a600080288027072c0e682f50836077a000c0010506004c13e85ae8027021c24681f103de004c416838b104d032618589c680970f140e540218456224a00dc895111e08bc44340138002041c079400b8882101c0a9400191aa008400082790bb9000646a80210bba2354010800b0b9a07c4009801b03de09ec2e08049000203cc2f6804b0bee02240fc819502b100862268397001714c413d8279001614b4009801b004203cc04480e901f6257c0a0899f019103ee29984930a7903a6185813f01d22552005c53104f614b4009801b03de03ec0798089034a002c1758184834b004c29882790a5e03ec4be8537004203141b541a388860e8422f411188760894451405182220144256406980d2077a0c3c1dd03b6106c17d4011802200340c3418d9132063444d41a183ae0e2c226412588720492025c04b05a50096173802480ab00dc02a419f888a0c9200fc011003d067618582c0832f000c14f419385d624f207ac14712320072036c44d01ea075a025c2d905aa178a015c3730899002e07d8193001612cc2f4400b801600ac44d400b801607bc036400b843e148c0d981e505a20bb417385bb0be60a1c0e382f304c6023444d880d005e048c005878b047e012c4a7400b841e002a0cac1f103de039c42682bb033e211a0c9c8d501f617b410f8610830b0c84156415389561172093c2ed094103ee46a858901f616cc29340fb84fa15d207cc3fb089500ae01580fb0ac100ae01580f90bd104961ce89a281f7155c097854a81f304942bf40f383e207bc073c23b0fe6217c1168854810f07c40f7885710c208bc43d406d86ce2034427405385ca1282015c127025615da012c1750595000607881f10026006c0f78021056600ac029806d004a021c15f80c51032206c1148821090a08542818001098d021e01280fb0ba5009607c806d00a600ac0788013004a07bc0108293010e054c06280c9087a039c079818505ea03a40aa832f127106160f881f5058d03ce0f88013004a07d4200815501d20bd416340e781e2004c01081ef005601b40a980c501f2014c043801b004a039c0c2831303260d5c13d81b9003607bc01080eb124624242148297053603cc458419381e2004c01081ef005601b40a980c5004a006c07c8053010e039c0c2827b062606e400d81ef004203ac4918429116212940e4848d12120a5c14d883881cf03c403681ef03e207d416288d70626039a0a9c819052e207207dc27b00a5039e07380fb01a601b40f881f511ae165207dc829052e209207cc06d04a2014a079c1c9107103a60098021018a2444064406d85ca014e0788053050a07d40f88311058d014e01581f103de014c40c881b00da08bc410406d83e200ac029881b01e2004c00d82b305ce02242a887e900da0854410405381e2004c01080c500a6072418580e905ce16c40788013003607bc04487ef0aa207c4159806d01e603e40c88837042a20fa07cc85d042a21e2079c1ef09362382074c01b03de03a407c80f30fe103e60f781f1109a08d442a40e983e203e4074822d10bd03e60f8801b03de08ec079c2e7049d03a6078801300360b9c044835080a703c40098021018a032421e81b908e611b40f8801b08ea07d40f7889d00a60a1418882450f5e1ec411687870342093a029c1b9005611cc23681f103e611d40fa85af062209143d882770f92033c02680fa805703c40158285005603cc05080a50132014c17a85d7130a15d2029c1f103ea159a015c31101e207c40f9801b004200ac0748276805703cc052802b00a609ec1ce85b680a7006c2398971068e09ec18880f3014a014c015809903e207d41a785b7034616f428f830b023616c424985bb059e257c0ab8551032a065c07c83dd10e1014e02980f3805616b413d85c480a7026400981f3004a07d40f780a5014203cc02981fb04ca1ebc183819d073a21441be80f9065e1fc40d2815306aa0cfc0c9883483f709943d641a58026009421e84f2833b15ec2ad830b05b61792029c02b01e206740f881ef04ca21340298854834702641a789850b6d0676189831101ce07bc132882481e703cc05082d103e207d44c3819d02ae22642b6419d85a207c40fa88d70ae903ce015809912be255416881f103ea261c0c5809d014a03c400d81ef00420acc0fd81a3033a1fc407980e91049068e2f284930bf906760f881f5087a147c0e8819d05ea0b12015c1a306de0d4c05080a50452026407881f103de0dc41708285062200ac11d826510a900ae07881f303ea07bc0d081a500560e7428f830f0aee07e421887af060d00ae236801303de15ec2f2895f03f217f419c802b10a50c3e28f830e86e303c411480130036022405281f103de0d4407c806f0ab60e74416436f86de266c2c7436f845203c40f88013003607d40f7836f10b2261c044436f85ce08a407881f10026006c0f780890aa601bc3f941a383de07c40d181f1045620ba0d1c1a310990d4e0f881ef02b1) (ReplayFast.packedGroup 6 0x54a16ac4930e090b4e01482cd881627720b4c16900510b061a1835a857b252409f87eb12aa02bc014817308160c8a00ac30d0876100c088801511390ae60578097083e0442031c40b04c625b40b789a1033e23a4031841d005202440884033806e00ca117c22f09990ac605e802881a70edc069429b85c6248212bc31504ae0c341318069053e054c0bf83b9114901a60b2813100d105160a281aa84e70a7c21281311151098e186899084a308bc121424f881e265a122c255048908f611e8272846f125428a823680a3122c2878244800b0014028424d800a1442124c0050979091600284ce848700142734241800a13da11bc00509c908c600284ae845f001425c421d91aa0872061c0c312950876058821d045e09e4118874084270cbc2068212846301243b384890eea124c3bb839d081a265a117c75d043b16cc05842158c1a0c2c14582e3129a05f400f819503c7054c4c641d981ca041a036c06d038d07261c8899683630a2c4a9402d886e00b2058c0b111aa19f2058c0b10362122433a844d08960e441f989970cf2124c1fd8669122618a20d8c1b1016302c432941b18c6e25f433a86371136112c1e3811b07e625cc33c414d836a0ae417940d382721482058c2790cbd002621c80ad066e1472002c005063e0c744bb4005800a235406988d5000a162c0d880090a3e072c305830d04a1002646a80050b1606c40048613049a053417a82ff03a2106c20f84930bde04fc09b81490ad202c41fb81d90c32025c07d414d91aa001400486130b1606c424985ef061604dc0a481d1083622940a682c70a8d06c600288d50b1605342a380bb064902c605881dc829b2354002824f00132354002858b087600240a68547039a0704192414d800a23540e4858b087600240d8839d0299072646a80050b1610ec00488a28363001446a824d0012162c21d83f3029a14841978947076e23ac1ac8345000d053646a80050b160c6418e860b072a0c3c1bb400991aa001406988d5000a162c00481c9029a05040a58139049a0fcc00a8619092e17e40588969000e054418340b191aa054c2ef40158392052c0498015020e018c117400991aa0014004860b0162169c2ef800511aa162c0a5813902a60c544c6818f0c32125c2fc818503b5063e22280fb03c502c646a80050bbe266c13e854680132354002858b0876122408885ce800b002412683f3000a0b9c2504005800a11341c9857d00120e5c2948083049a0fcc109832f0b020e441b082830ae223e405882eb092615e2058c2b1046d01361978212801300142a6824d07f216141fd85b30a5200240028489050215ca004c581076a09341f98230800f02c405f8028800b093418c8009009a0fd40028007010a17fc4cc88bf028208742f387b50f3e06f414d87aa80e7073c4af82f705ea02d405582d4800f0fe41224005809a0fe41fa824911420c6410e87b5065e0c643da81bd0f560c6c3dd8007000a171c2f5834d03f21f1c039878280e30e7410a405f838202ec21e88690262098a026c319009a150402f83fb0c1e26ec10e85c90f6a0cbc244860480bf15942a08083043a001c002878300e21f1c16688ee809b0c6418d821d0f761ed41a483970f7d002602689d1009a09341f9800900be05bc4b5896d00260bd418a83ef00c603ac04881d1083a23a20b1c0910352277c01a802880bf0fcc02f87eb04822554489813f05a60bac057803d0361017e02f821c812b04fc3f5895503de05cc03a81a880bf06d41604013802625b409e8131058d0026026818b07b209341fe84e909e21314283818b07b2002400382410b3e058c0b7847d1091013612683f300be0fec04a804d0482167a026c3fb12e217d418c831f06360c7416b841905e21eec3da834d0f8e1e0c026818f0579025618f831d04860ed421d83d1029602544fa80850b3102561da844510d6024c04a80fa860310ec4518445076a04e40a58093012a03ec0148343045d024e22283b5087606e40ee88a5060a03ec180809280bf017c122c55d048a12242aa42458b660a04292405f8b6614944e382f506161564120854f088a017c45282450926158a194c30d127d004e0b7896b12da004c17e82f501ba22744e281ee864f0a0c17740d38b4e075c46a80d30a8e09f42ef432581720c1a190c3bb02f204dc459424f8c262354249824e861f235404c80a503a60c342e7430784a2182a17dc16702e207ba16ac87d058e05fc0ed4187858e061a169c59109121662131c1d105ea0b1c0ed830502d6098c0bf42c781ba0b1a168c96f052e0b1e06c80288583124c2cb42b58282073c43482b485770b9c4df42b592be0bdc058887d02fe00a417a841113be076a14fc31502a6076a14cc297062610ec0ed88a502ee109c0f7821104c90a5e06e896884cb03a41054263884e084212ec0dd0489094624485ce849f01242f7424d843a0c6418d87c50f760d2c3da402d895600b2125c43712b1092648989990ac5091606c80e90381090e0da841883ef0a2c0fb41a3886a068a120c1b5043908ee04181a8846315f44f98580845f11144a0422d82a6078a112c895102a08c4449421d863a0c7c20c4215865e103c21c8141110214741db80b1007a0d8a109c39d06c508460f7890b012d083e09881ee83f706140ef415584c6071a084c10904b6025a0a8c02902a2)))) (q (q (ReplayFast.packedGroup 6 0x9560a181e705020074225819107ea093624b874e832312cc3ac408184a20324040868101920e8c22583f307f6265c365408184a202040c841dd873e09520c8c3a30322112c0a3c14707f20fec3ac419184aa112a08bc28d0276045c29041478d420fd4351408184a2112c040814682f30f041c28418828f113444d811b028e06441fd89ad0bb20e2c1c484bb049a20c43f6834d1065020644d811b0101051e4d684b30d4102061f980d9088a051c0ef82fd12ae0204163414787e603640bc80fb010301dc4bc402b8056071a011c02301190076175801d028e104427a80811231050e2058142834b22ac4aa80b5015606920a1c1dd028607740b7807b035109561f9899684a309544f0825084d30bb4142425b9226200c4aa425584a2095412cc5b30c41095607781ff08960fcc1f884a084a316cc32b42478c121aaa122c3a90b45090e23381c6847b0e8c4db418791be061a11cc1670bf5088613e82210e9508d6206849c844309f4140872d044209f414182350e2d024e12e809283f70c4c0fd423584fa0b6424981f9046a0e8c3ad843904721d4411e81070d4a24ec3674239850e125c11c423d899625bc082894a844309f4140872d04fa0a0411a83a305061bdc4db827d046a0e8c141822103ad08e614e86850eb908d613e82810e5a09f4244875684670bdc47b422b85ee046203bc07d00ee00a20eec96d0fd60b1a0d2c17f083a106c0ef81dd05fa037416381a5023108861108716844f0a4409a894484430e2c44242198722043a0c3c1bd070102e605c82c7030e05ac0474203827a07320fbc41112be050417d81aa80eb01d401441ed88220bac04184f4826704cc0a1802883d707ac0f682f28363046c49b4149888a052209bc30b12c604dc0cfc1ef03a1060e46a86a50d5a09e42448698825b04b4163417b867a09420acc159010a00040bd80ef133203e43b8417b81de0004042817b043a1d8424987710896041c1f98327094105ee07781a10e0d0566042800102b203bc36c415981de180c49d80f9046d041e14b829901b2041c13280e905ee02d40f781851289053624d880081bf096c06f409785c606c2029c40d00a5023624b86c680cf0f8c20c400582aa0532000c0850002089c0c1844c80030214113809700ce0234002800102b1019e042808d02f603e4033417b800a056410c840304f60bbc250408d811a0214113809788960fec2d98672811b021411383b5080610cc22683970716075c3204087862206e418582e303e60a2c147829b012e12a4043817b0556080c01482a904b60882033c76902ba1c12000c445062a10ec10c84031146067c033814b0002054c250825b048e0bba002c227010a00142d98632800b089c0ac8085031a001416b893b0896113407c83f303ee227c332808d060507de2d981f6800b0014320889f0dd106360c6844a81bf0c4446140db81b6037c014422784fa0562112c4890d81088e05286b2811f088c0474221854e0a8a100c2ed112d07fe002821c8207015c08141f3862207ca0acc1a102b107de002864e83d3021434f415982b2065e04286f082b3021422684090d3e0564180844b07f61d4a0acc6c907b206cc07c85d511360e1408e81590831060e1cb862482b30ecc121414981f6077a049c43b088a024c05a830480ff01fc0ef412d861605240e5412b86660d72094c41b11d903060958680804305640108233097d008642a822b10bd006e00d8021046608e444140b3844a08f44088235111d0086010888a812f086c0c182ca811f00a41588096802f096415c400584f207a40028129011e02cc3f580c101da07dc00b82d2811f04a44fa85b3011e112c32e83fb078e226c30d4129800a04a410085b3000a04b41da82270c8e12841718317044207fc07382a5032e108c1e8422785d212820ffc1ff0686016602c83ee840325c42228005051e16cc09683b500ce0fa41a0822704fe12840ff864701ce09a410082a5010e20ac243412d811e16cc09641ff8612022442088fb006e09c2096c62f089a071c1b984b30ce502ce0b78965058a1fac060839d13ba0dfc05981f681830c240ff80c1028609c2059c0b301d5019e1da83e900ce1302046c33512f500162d9824505e2023418c844b010a0ef41ec89f50c8214d449d83fd09d222640eb889b01aa04b4002408d86320bc412285b3089602141da8401086606cc1de826107b227d433682871276071c1fe82f309da023412a4319848a023c2d989f5060f021431942f18b6609144fa80850cc9091604785b3048a0a8410f82790cb90a862498634848b16cc04786310966199a102c3b5080610ca0fbc205016600a20abc2a10941054617181f6811f0c340a881cf02a216cc130830702ae0aec1788319029a075c0f5808f04890c6633784930cc50bc632184930c7d055e0a884090b6622844ee82f102ae0b12183c06302a30c1c10c88c5087610242d988a1061a0c64232889d02a20d0c1f7815782ae226418dc0850c810c66183830f88120c02183c5b31142112c22682ff07f60c0e1c9867285ff0e4c31242f1861a04fc3f582f0858b107448f4205840a00a2157c36901d108f611e82248547000c151427184e20c0c157422d862a08b2102c22309fd05d614882c482e705d4102416982e605a2178c1d3056302bc15842d7888a0c5445281df02f2) (q (ReplayFast.packedGroup 6 0xc4328866702fa19bc18a80cd04ea00920bec1b3050e090a0a8c07b02a208720bcc89f0e55055e059807b0cb905460a3814f8366112c226838507b610620a3c0b300f616cc31a40b3896602ca095c44d036605e444d40b3816601ec2d9862e8167031c03d8142815b0c4c095407b82a2053c0a3872b00f612243a9407b85ce0e8c05984cb084e106c0b6829705a202b403d851706f505460a3814f02a2055c0a6c96b05fa05bc4b6889b0896046c1f98957029a06a20abc24d0eb105460a386cb029f051c063805901c2066c0a7844d0722043c04c81c6829f1b5424b86dc829b01ec163414784fa04ee2498008825705b40d7838300f60a4416840b3852202ca094c50906bd04862d9863a82130b840a3410784461ae437440df837e037a043c9551226204c04f818880b30cac013842701c201ec084817e80632784008401f844a1b4a008c011052609e400e4011803e112c00883f3073a265a008c293003a09f422580310022021c02c8293003a08741fa810706220a2c17182de80b31a241fa868a8063112c1f98031073a03141a1805906c100c6090844b07e600c404381290cfe12cc34b412982521a0c00286a882530a4c00e827d096616cc30d4121852600740438011089a0e5c30e40878526007422583f307f20fec09089990252057404380310ed9021e043844d072e09f4337412987f60044149859d046d048622583fb07f20fcc149801d024206340ae812900621b52090c01107f20fec0908293046d04a64fa827d043904862d089f50b39045e1cf81d4818b10f443f819c810310344f940118526007413c8011003f0a4c00e827d0075004600f8293003a0c5404082e3002203142698212818b0a4c00e831503b60a4c00e801f062a09f404082e3002209ec48b8212810309ec18a8117018a02040a988a5024204a40184121891a127a062c27b022e0c5400889f502a6031208bc439076e04ec08b812107a9031618a81db062a004413d89a7018a246409089c3022e019401440c5934e0c5413e80110872266406288a5084e0e02008c439066e053c45b83d50022212a094c4270252201c4f2412192320f2c1564081866e053c3fc83e6803f0a4c00e827d003e00ee0ac818f0899007e149801d04fa0a4c00e827b003e0e74247401f8526007413c803b0616055c10e8215091a007c040812104a60a4c00e821509360d8c1b0891911f20532090c3f507f2041a040c4470369007e149801d00760c2c1298293003a00ec13c848d0c1a02044c6821502ae0c2c00f82bf02420d7409489eb0459048618a81bb12320cc44e18277094e2494090403b8526007401d815105160b8c0be81f3068e09e418a848d0b96064409584ef036100ee149801d04f2065401d8315037212340d281b1134e03141be894b1232229413a80e68373111c0ca81b5840e112a0d8c1db03be23644a541a58022077c4a58041025100ee18a819912ce246c1ce81df053e106c213803a832b0a4c00e8315088a0b5c452848d0326040c2d44193881225e2040c30b01c603940ca808083230d841ae849b13c9063e1cb82fe8113016c044403b80760dea0abc315064218340a9898d031d041e24b86a88047046c4d6401d84a20a0400e872700121bbc01181070d8a01b44be86570e8a0e8c0ab87491112093c3a34157801200743778727020e1b144be874500da195c1d180230816055c4cb874682af0074393810709661b12083c01d020e12243a24107803a002437781b5004616cc32b89890e8e113422583bf03ae0e1c20c401d80460074083828102ae0c240d281b103220a2c0c986cb00da19720d8c49703fd0696184813f065a07fc24b81918b6619620abc28102ad041e0048023003a164c11b80b91316041a0abc88903fd051e145830b027e0aaa00ec1a10039050e444821c812b0e3420c401d8012008c05c8095003a1bca04ac0090046025444486f4812b102c04a810789661ad205cc5b30c79008e00480230dde1a6c0ac815f0e92112c1fd89f50e8d008e00480b900461a04343806d0c420a0434a80050d3a025e14582e305be0bd404b4023801202e4225810708960fcc018844b0b661884140830b041202ec1ce843d07e606e418b837f02ae008a083c0010d46051c24b88750d3902e600481590286041c0c6815f0d9a112c1fd80b88287041c4cc844b07e60fec018815d0e9d041e0ac844b07f20fec37a89f50de502e64fa86ca81670c4c1738382811b041c12e813903b612c4087406180c225a200dc0b3122a006a040c2b70555019e21c8125065e0dac21581b107a9008e217825e8013008c0048745011a094403386c5010212243934067804602e43a481b3004600243a2808d092e1d0c4b7839306ca033c033838e8173008c0048745011a05bc4b680cf07260d941c7833b1341002601180090e9209440468281092e1d0c18982e7050608e438a823d05a201ec471400980460944046805f0d8a06cc1d1896b081625b417e8009038a1d1a046c25100461a6c0ac80f90e8e07742254081865224c41318131083e02e2004c0dd01b221f40798009058d008e12880230102050c0d281e703220234366419183da064414081e703da071c0d9825512fa0db41d7872a84ab125c3a6414382b21a7c14084890d2902060a1800080470944040814304aa0bac06480230d99) (ReplayFast.packedGroup 6 0x1d42015c01d0996106c173896f02da0c4c02182c900c20bdc46681d0804b124c33d401d91aa007400fc0010ded007646a800113361982009c95f039e0504012800702e206a402d823280231044015400985ea077a000c031001209f42d980130002004400f80f90cce03bc4fa821c800300dc225801300760004035801d043a01d421c86be80eb00740ff821f127601d200ec21f07e60fe400e80b300eb227c34b406b8002112c009803b043e01ac10e893b13ea189a035c3f307f202cc31340018b66112c009803b07e60004004861b07f20a8410e83b5042601dc13d81988077004c01d402b85ce00aa027c1d7113207ac03a402b82da05140154001800201ac004800104fa01f42d980f9009e062c004844b0a760fcc250824104f6146447f82ee80fb03bc000407381c6263201ec03d045900062d98000807b054c4c680fa8003000401bc27d0011000600980370162000406a80110926189a01bc0131112189c00e861f09120354312401d84f20022009c0830013004c00f801d001200dc49d80f90d96112c22683f3039100de009801f031600742d98073074600f42d980730026007c00e89c705ea00dc0c580b910fe052403e819280e7004c00f80d501b100de0778013806e004c351800100e627d43504073806e004c0398681003a0024060889a80e700dc00986a30002007400480730126124c3504073806e16cc0484013802601cc0ff4037806e09640468037019a16cc042865a811b16cc046409181ae1882046c01d001200dc06940778a4207f4109404382da146a01ec0930119007601e8073034200743438043034200f40398687012203e4379803700ee1bd205cc0f90eb101de05d839f00ed010e49d86b4807b02e44cd8043007a0074317893b0c41010e4cd801303fe00f406d801d0c5e125c32c836708220b9c0218866807b036c4cd803d0c4201ae06a801e807b16cc009830d082210ec0a081d3015e07fc24b8659004a0ac401e806a81b7266c06cc01d01a7124c32e40c1825e030203bc11706d226b4200832f01a601dc16080e881af07fc00940118022188a06ac39d04260cbc20680d306b2017400381d5055e251a062c8df125e073201bc0ef006d02364e382f5038202ec046403784fa007401b827d034201cc343403781220e8c062827d006d031613e809100e61a0444d821f0236267c35040378122271c17c82f5038202ec1ec80730926031427f81db021e045401b8184818b0974350409184fa01cc00f81e8810709e40094075871a035c06a841904920f940db40738502004a038c999018901b600e874a809f062c008401f83160562009c01300da013c04285b30c9d004e0428013003e01b402780310e5e01d424987368027007c009806d00e2105c041807309261cf2041c08302821ff40d44073802601b40b08083082e01cc17387fd035d01ce444873280e300c404183a911e6168c0de82830e22238c45a80e6802701b402780130dd201c4086863a80e3004c0368031009e1ba404183a9048a06f4141839310121b8a036c489009e01c40188013003e0684039806d00eb050420284b5041601040558169047501ce2d9864080e301c4009804f01e208744cd8497021a0aec37f407180e206840278013063501c603981a1003e013c009807080e7013c018807309121d84249877080e71224444827d0ea501c603884890e0e125c37f407185ce07da036c48905aa1be2027c1a1003e013c2d98013006218fc24980710c85013e00f89c705f207040988869017601cc02780cf03ad013e027806c80e7004c00f8989138e0be40e0813110d202ec1d1806d01b61bcc249801c80db13fc03a810e804b059c113401f8026007c036802503420c6c08381c6804b00944cd830680db004c00f803100e60244090806d0c9a087c32880cd882202ce0e4844c81230684039889f002601cc00f80310c7e06cc44d8295048501ce00f81a1002600962d9862c803f09f400f81a10026065a00fc025003d01ae17381710359010e1f08898803f0684225801f0026010c10f805984fa1bca021c01304fa1ad200fc01300621bec09586b68027004c021801f043a01360b785a4808716cc02c804d0026007c018895f0282080446f84110166027c0e782f710fa01cc04884831196058c0f28041008604a4246806b092e1922039c1cf05ea229421288e680b3004c15a804d829e11341cb801f060e11340098411039100ae14f81350355007e026802b04fa007c0098411015a1d344be8728803f00ac026801300e61044056801e8057004c066804d092e09f403986cd00b200ac39c40cd92da037406c80f302de101411d4059829a071c4be80990eaa11340708059043102b617380ac809b004c012c41101060132009c5b3004a0334009865c804b16cc00980cd004a01a432884890ce50336066813a808f25b44b582f5136a107402340cd8026031c0a14027899605b41738027083604f40d381cc81670b9c432406990d201a40b281e302fd01a618a829f03be04c40348425045501ee0e8800704d2234a013c4cb02da09ca009c0250166009c009875900f6009c12640b3804a009c09d407b89960a5c18982e708360e0c17b8291033d009e013832b01c2106c213816b02ca07bc1088203005100960598147004a05e40ab80258b66054403d81470166))) (q (q (ReplayFast.packedGroup 6 0x21400181c7013f09e404f40a787520e9404b805b074a0ea404b8489013709e404340979306000a02cc4890121012613c805a807301bc3c3878504da09bc135803901cd011e13f839d074a0ea40018047013e032c2468822808f0e941d4800504fe0ea41d28003073a00bc0a9848d0452059416d8049008e0b9444a87d7090a07ac120850280930ea42468497043a102424e4047822e122405c403b80760242009c013043900be016801c80472354001400b80460434255802f0e0a002c38584970e020b9424f402380461c14017c489008d008e08684ab00b2190c086802f00921a24372806f0742002c38584970e02025c22e80c30dd6008c37d89b703f220144a88908812f104c086402f8d7600bc321889f008f1bac13c86f2805f0434023859d005d011e1d586888087011c021827d012712240314047850209f40a140438086024c13e80470282263c064805a808f0a041d1827d0506010c489805b0286226c08d82eb02aa055c02340938506024c0218281012e266413e805b04fa27d40a1897d00c5025e13e80fa8127010c140827d0136024c07d805b05c6226c08d82ad123210341e94093808626640848093012e042a04dc04301362664053409b8502010c04d80f5014f041c24b812a8137026c13e81288137125c0a880cd005e03e204bc10d02be04aa049c313052e04dc20d81df114a05dc082812c80f7266c079404b861a012a03bc131027901260788048803b03c400e406b927600a2034c0ed029e24ec079406780ee124c049404f933603b2014c02d1306036c4c7806701a5008e17184ab0949001601680038052008c171800513da0514014802305c60014185828b0552000c06f8311057e086c05b4023809e02ec00280290046244c2448134809f00a40028023057a013a011c023005300a40028069022a02ec24480d5026901a624980d8809f001400980b0805f24ec017404585ba0b6c04940179286005a018c15b0512047c1d88112805f263c11b4005800a00a613c8144800b01ec0148069000a24ec01180d8800b02ec014800500d201ec1898971005e0b8c268803104f60512018c0b1029201ac16e88b9038e226c43180a7013604740bd402f805201a403d893b01b100a605d800500f6051418a802f05ce09ec0358011099625bc08a841b084e0394071803101b20b640fc812f1266070c09a8099030e210c13a8381008a00a2018c16d05ce04cc1f5402f800a05140a380c7092e02c2002c09700f603840a2802f04f202ec0188005043a05cc0a3402f8366036410f81c7113600bc091804e812f038403d80691276057406c8097028d01c6041802d00f609f402d4023805a051c034802302ba0382011c02d028e125c10e8445028a07840118135091209e405d402380d201c403d898f1136008c08a408f9336023a04fc0f102c602a404f4029830a05d4014416581ba122406d40a982ca04d4054807a82cb0294050808482b3056407d4163814602940434079836608c403c850b038e0eb4245836d0831058606e893b029904f60fa8443086e083c09e82c70609021e46a808682b3124c0364157855a02644bf40018002091a0a9c001030505460008616829f0004346414d80021a620a4c0010a89051e0008670828b0004330414380021cb20a0c0010d4904fe00085da827700043034135800219da095c0010eed04a600087508243000436b411780021daa08ac0010cf5043e0008772821b0004386410b80021aba083c0010edd03ee000875a81f3000437040f380021af2077c0010e1103b600086fc81c3000432240dd80021cc206dc0010ec50366000866a81af000435340d380021d92066c0010d61030600086aa8177000432a40b980021cd2059c0010dd9027e000873a812b000439f409380021c6a048c0010e25023e00086e6811b000438e408780021b0a042c0010db5020e00086d080fb000436f407b800218e203bc0010e4501d6000871e80d700043254069800218aa031c0010ead016e00086ce8097003400c804b0221012621b88ab0039011e13381c2808700041104031836622640eb83e501290096000801d00260874021867700620092021c001003a005c0214031828226b2015c013043a25b4015896a803b004c10e840b003a004c10e840b002e00c44b6896b018e202c17a8047087a01ea023c017002608740238031802608744e8800113361bf4249870c804f000439884930e7d005e13c8016803b110412540178026087403180ed00260874131801702d2102c1628965061a2274166801c804b0004012866a803b04f4098808e8027004c00e82eb006222ac20d8027062a096c45240278062004c4aa89131026027c175801d021204fc1ec8087139a06ac01a827b121d004e08580010026007402d866b004e01243af40278002009c4cd86fc80b7000412b80690e6212243b140498002058437e403b800226c2009c0010026007402480690076125c381403b933600ea024c00104f2012424b876a8093000424484970e6900ee0008013092e19c2009c001003a009c01d80131336124c06a870c8027000401d84930cf61044009403b803a009c01d8279133600da01dc0010cee00ec021c4890ca900ee00088bf004900de00086ed09121c22018c279003900b6000804880570bd44da401d803a00b4000802b092e) (ReplayFast.packedGroup 5 0xa4000827b00d9003e0048005001a056400b810b1276003a00bc21f001f003c026401584fe0002007c27b000100360028003003a0134005c1b3130607ac0244009800a000c02780090926002a004c99b00050006004800d00020324002400180860002003c2790281000600d8009001a003c00082ef0626005421e870f10fe005c28f889d017e0bdc0c281fb084a04641678061000d005e004800d001e00041778313002a1c3c001801703b603dc05f88d0802f0024006800f00020bbc18980150e1e10f445080c5050a09d40738066802b003400180090046147c00c805707ad0006004843d11420314006800f0002011406a806711c60664019851f000e01744e54001801222840068000801f017c012400d83460026006800f002e110c21b802b00ee13ec44e80b5015605fc004400f801a00bc028400d91aa014c46a800f01e200340a98045004e0bbc00a806f0fea239401a808904da008200ac00f004e03c403a808d092e1224033821d002a0242013c153008a003c078800d006200e43fa806f004d00e60818969108100c6189800f01e200340a98023004e03c4018803911be204c142829f0586039a018c02700de02f401f80410fe2006c3fb803106c607e424d8094804f01d401d8027017a0162013c185004d00ee0578058804f01d4189809903b6033c1ca80fc8047040c01a891703b5003e0218022801b2354006830d0396044421d800f0086012c4398003003603dc13c80ea801b010c0018153050a0c5400d8019007601bc0064019914a076c20d81cd00aa03da006c0cf01c6039407f82650062124c0138489021d0006001802f02a610f406b849302160a1418a8073001a07c444e81d9088a03a44b48000801b054c03982f705f200340748265017e001c16b894502ee0002006c315003200340728065053d010e46a8042809b016c04d804d00e1014e0218004809b010c001807b009a04842448085092601f4189807f0426267c029805480ff077c2128080809b0134028c0430005013603d802d0106124c03e8489010a10e424b805b01f20c54222804d08060ed403f40298052020a024c89f00a1011e0018047012e071c04f8062808f02142448049010d00c61ca80da80370e941d48005073a011c05380a904f21234001801d0722023c0028153008a000c01d806f01fe0404067808b00360bbc1598181043a0254052809d0276036c0fc80d1047e085c018822e812b037424982350129006e058806f014a036c0fc823f041a006a058c027081a128a047c1530006023c4cd80ef126a02ca054c3a507521234002806d092608d407d40a787520e941ce80a700c6)) (q (ReplayFast.packedGroup 3 0x9ec0018129000e013424b80f100120c3c10e400780d600164cd814f000603040a980f1001210e4003814d092e227c10e804d1146111409c814b007a0502001c0050006004404981428007003c002815304fa09ec001800100d60132002c00d001e00440218003000a004c06a804c8027227c0b0401180a20044078800d062609e442d8124802300540788046801f003c13c800f001a104405682050026013400180110146004c031804d04c2104421c813f00f100460068411015a081400981c70099003e007800d082202b41028013009a000c0e380a10285003e008800d80a203c4004c005001e0024001800d01ae) (ReplayFast.packedGroup 2 0x6006c0028463000100162098000800712ac000c051000600b4078800b009a0094000802d1336007c00380f1001209e406a8036800700b4001804d001a001449d8028801b03c40048411024d001e4cd80688007266c001827b003d000e078802d004a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14973 : (runProg 6 (evenMask 217) (s14973,get4 s14973 0) p14973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h39 h46 h62 h63 h80 h88 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u160 := (R (R u32 (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u58 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u59 := (R (R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64) u191 191)
  have u55 := (R (R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64) u191 191)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u50 := (R u58 (R u54 (R u49 Z2527 49) 54) 58)
  have u51 := (R u59 (R u55 (R u49 Z2586 49) 55) 59)
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u118 := (R u54 Z2734 54)
  have u119 := (R u55 Z2787 55)
  have u23 := (R u63 (R u55 (R u39 Z2807 39) 55) 63)
  have u57 := (R u59 (R u58 (R u49 Z2895 49) 58) 59)
  have u122 := (R u58 Z2946 58)
  have u123 := (R u59 Z2999 59)
  have good : Claims4 f s14973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6799,(R u1 Z3 1),(R u1 Z3 1)⟩,Z927,(R u100 Z2270 100),Z4596⟩,⟨⟨Z184,(R Z7495 u116 116),Z184,Z184⟩,(R u120 (R u88 Z1243 88) 120),(R (R (R (R Z2652 u36 36) u50 50) u51 51) u60 60),(R Z4907 u23 23)⟩,⟨(R (R (R Z379 u16 16) u24 24) u136 136),(R u93 Z1492 93),Z3793,Z5251⟩,⟨Z557,(R Z1975 u118 118),Z4163,Z5968⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,Z983,(R u109 Z2316 109),(R Z4737 u23 23)⟩,⟨Z261,Z1336,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R Z4972 u23 23)⟩,⟨Z463,(R u113 (R u65 Z1695 65) 113),Z3868,Z5397⟩,⟨Z605,(R u120 Z2070 120),Z4229,Z6196⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1014 u24 24) u148 148),(R u109 Z2409 109),Z4775⟩,⟨Z292,Z1391,Z3357,Z5090⟩,⟨Z498,(R u100 Z1799 100),Z4027,Z5494⟩,⟨Z671,Z2140,Z4294,(R (R Z6318 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1095,(R Z2484 u80 80),(R Z4821 u23 23)⟩,⟨Z334,Z1442,Z3647,Z5178⟩,⟨Z531,(R (R u100 Z1869 100) u116 116),Z4094,Z5619⟩,⟨(R Z774 u80 80),(R u59 Z2199 59),(R Z4404 u23 23),(R Z6568 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6811,(R u1 Z16 1),(R u1 Z16 1)⟩,Z933,(R u124 (R u100 Z2276 100) 124),Z4602⟩,⟨⟨Z188,(R Z7546 u116 116),Z188,Z188⟩,(R u29 Z1260 29),(R u62 (R u54 Z2754 54) 62),Z4930⟩,⟨(R u88 Z391 88),(R u93 Z1531 93),Z3800,Z5280⟩,⟨Z564,(R u55 (R u39 Z1983 39) 55),Z4170,Z5980⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7071 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z989,(R u109 Z2320 109),Z4745⟩,⟨Z267,(R Z1355 u122 122),(R u109 (R u93 Z3151 93) 109),Z4995⟩,⟨Z474,(R (R Z1733 u36 36) u50 50),Z3979,(R Z5419 u23 23)⟩,⟨(R Z613 u80 80),(R u120 (R u100 Z2075 100) 120),Z4236,Z6268⟩⟩,⟨⟨⟨Z88,(R (R (R Z7301 u16 16) u80 80) u116 116),Z88,Z88⟩,(R u88 Z1021 88),(R (R (R (R Z2456 u46 46) u47 47) u64 64) u176 176),Z4787⟩,⟨Z296,(R Z1409 u123 123),Z3496,(R Z5106 u23 23)⟩,⟨Z502,(R u100 Z1845 100),Z4032,(R Z5515 u23 23)⟩,⟨Z714,(R u58 Z2156 58),Z4347,(R (R (R Z6328 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u88 Z1122 88),(R u113 Z2506 113),Z4832⟩,⟨(R Z348 u103 103),(R u124 Z1454 124),Z3725,Z5213⟩,⟨Z542,(R u109 Z1906 109),Z4103,Z5673⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2236 u123 123),Z4442,(R (R Z6716 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6838 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z958 u23 23) u51 51),(R u124 Z2284 124),Z4654⟩,⟨⟨(R u65 Z221 65),(R Z7612 u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1292 93),(R (R Z2942 u122 122) u123 123),Z4946⟩,⟨(R u1 Z408 1),(R u93 Z1590 93),Z3823,Z5314⟩,⟨Z580,Z2030,Z4195,(R Z6008 u116 116)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7131 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z997,(R u109 Z2326 109),Z4755⟩,⟨Z282,(R Z1359 u122 122),Z3319,Z5042⟩,⟨Z486,(R u100 Z1750 100),(R Z3994 u23 23),Z5438⟩,⟨(R Z617 u80 80),(R u45 Z2096 45),Z4262,(R (R Z6300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7403 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1039 u116 116),Z2467,Z4806⟩,⟨(R u39 Z307 39),Z1413,Z3582,Z5122⟩,⟨Z506,(R u100 Z1853 100),Z4058,(R Z5527 u23 23)⟩,⟨(R Z721 u80 80),(R Z2185 u122 122),Z4352,(R Z6428 u116 116)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z7453 u16 16) u80 80),(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1146 u118 118),(R u113 Z2512 113),Z4844⟩,⟨Z353,(R u29 Z1478 29),Z3730,(R Z5226 u23 23)⟩,⟨Z546,Z1937,Z4127,Z5796⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2240 u123 123),Z4452,(R (R Z6779 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6932 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R (R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61) u173 173),Z4675⟩,⟨Z247,(R u58 Z1323 58),(R (R u59 (R (R Z3023 u51 51) u57 57) 59) u60 60),Z4961⟩,⟨Z455,(R u49 (R u1 Z1669 1) 49),Z3852,Z5345⟩,⟨(R (R Z590 u16 16) u140 140),Z2045,Z4219,Z6072⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7191 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1004,(R u109 Z2360 109),Z4763⟩,⟨Z287,(R u59 Z1376 59),Z3325,Z5064⟩,⟨Z492,Z1763,Z4015,Z5475⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2121 109),Z4285,(R (R Z6312 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7412 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1076 93),Z2475,(R Z4814 u23 23)⟩,⟨Z328,(R u32 Z1424 32),Z3635,Z5159⟩,⟨Z515,(R (R u100 Z1865 100) u116 116),Z4071,(R Z5566 u23 23)⟩,⟨Z767,Z2189,(R Z4393 u23 23),(R Z6532 u64 64)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u120 (R u88 Z1231 88) 120),(R u113 Z2558 113),Z4883⟩,⟨Z366,(R u93 Z1486 93),Z3769,Z5238⟩,⟨Z551,(R Z1971 u118 118),Z4139,Z5886⟩,⟨Z894,Z2249,Z4495,(R (R (R Z6787 u16 16) u80 80) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6800 u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,Z929,(R u124 Z2271 124),Z4597⟩,⟨⟨(R u100 Z185 100),(R Z7500 u64 64),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u120 (R u88 Z1246 88) 120),(R (R (R (R Z2653 u36 36) u51 51) u56 56) u60 60),Z4914⟩,⟨Z380,(R u93 Z1493 93),Z3794,Z5253⟩,⟨Z558,(R Z1976 u118 118),Z4164,(R (R Z5969 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z985,(R u109 Z2317 109),Z4738⟩,⟨Z262,Z1341,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R Z4973 u23 23)⟩,⟨Z465,(R u113 (R u65 Z1701 65) 113),Z3947,Z5398⟩,⟨Z607,(R u120 Z2072 120),Z4233,Z6204⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7204,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1015 u24 24) u148 148),(R u109 Z2412 109),Z4777⟩,⟨Z293,Z1394,Z3359,Z5097⟩,⟨Z499,(R u100 Z1800 100),Z4028,(R Z5509 u23 23)⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),(R u58 Z2150 58),Z4296,(R (R Z6320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7435 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u54 Z1105 54),(R Z2486 u80 80),Z4826⟩,⟨Z340,(R u124 Z1443 124),Z3649,Z5193⟩,⟨Z534,(R (R u100 Z1870 100) u116 116),Z4095,Z5620⟩,⟨Z776,(R u59 Z2203 59),Z4422,(R Z6608 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6812 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,Z934,(R u124 Z2278 124),Z4603⟩,⟨⟨(R u1 Z195 1),(R (R Z7556 u64 64) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1281 93),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u56 56),Z4931⟩,⟨Z392,(R u93 Z1532 93),Z3810,Z5292⟩,⟨Z565,(R u55 (R u39 Z1987 39) 55),Z4171,Z5988⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7074 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z991,(R u109 Z2322 109),Z4746⟩,⟨Z275,(R Z1356 u122 122),(R u124 (R u120 Z3307 120) 124),Z4997⟩,⟨Z475,(R (R Z1735 u36 36) u50 50),Z3984,(R Z5424 u23 23)⟩,⟨(R Z614 u80 80),(R u120 Z2076 120),Z4253,(R (R Z6293 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u88 Z1026 88),(R (R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64) u176 176),Z4794⟩,⟨Z297,(R Z1410 u123 123),Z3498,(R Z5108 u23 23)⟩,⟨Z503,(R u100 Z1846 100),Z4050,(R Z5516 u23 23)⟩,⟨(R Z718 u80 80),Z2177,Z4349,(R (R (R Z6346 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7443 u16 16) u64 64) u80 80),Z141,Z141⟩,(R u88 Z1124 88),(R u113 Z2509 113),Z4833⟩,⟨(R Z349 u103 103),(R u124 Z1455 124),Z3726,Z5215⟩,⟨Z543,Z1924,Z4104,Z5675⟩,⟨(R u49 (R u1 Z849 1) 49),Z2237,Z4443,(R (R Z6733 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6863 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z959 u23 23) u51 51),(R u124 (R u100 Z2285 100) 124),Z4655⟩,⟨⟨(R u65 Z227 65),(R (R Z7622 u64 64) u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1307,(R u62 (R u58 Z2965 58) 62),Z4947⟩,⟨(R Z429 u137 137),(R u93 Z1591 93),Z3843,Z5322⟩,⟨Z581,(R u39 Z2032 39),(R Z4197 u23 23),(R Z6028 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7139 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z998,(R u109 Z2328 109),Z4759⟩,⟨Z283,Z1360,Z3320,Z5058⟩,⟨Z488,(R u100 Z1751 100),Z3998,Z5447⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z2107 u57 57),Z4266,(R (R Z6308 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7404 u16 16) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1042,Z2469,Z4807⟩,⟨(R u39 Z309 39),(R u32 Z1414 32),Z3613,Z5129⟩,⟨Z507,(R u100 Z1855 100),Z4062,(R Z5552 u23 23)⟩,⟨Z722,(R Z2186 u122 122),(R Z4370 u23 23),Z6496⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u88 Z1177 88),(R u113 Z2514 113),Z4869⟩,⟨Z354,(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157),Z3756,(R Z5228 u23 23)⟩,⟨Z547,(R u54 Z1940 54),Z4131,Z5797⟩,⟨(R u113 (R u65 Z875 65) 113),Z2242,Z4486,(R (R Z6780 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6933 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,Z979,(R u109 Z2313 109),Z4733⟩,⟨Z255,(R u58 Z1327 58),(R u124 Z3097 124),(R Z4966 u23 23)⟩,⟨Z459,(R u49 (R u1 Z1675 1) 49),Z3854,Z5347⟩,⟨(R (R Z591 u16 16) u140 140),(R u100 Z2067 100),Z4220,Z6132⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7192 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1005,(R u109 Z2362 109),Z4769⟩,⟨Z288,(R u59 Z1380 59),Z3326,Z5066⟩,⟨Z495,Z1765,Z4021,Z5476⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2122 109),Z4286,(R (R Z6313 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7415 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1082 93),Z2478,(R Z4817 u23 23)⟩,⟨Z329,(R u32 Z1425 32),Z3637,Z5160⟩,⟨Z516,(R u100 Z1866 100),Z4086,(R Z5567 u23 23)⟩,⟨(R Z771 u80 80),(R u59 Z2192 59),(R Z4401 u23 23),Z6540⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z178,Z178⟩,(R u120 (R u88 Z1234 88) 120),(R u113 Z2617 113),Z4884⟩,⟨(R (R (R Z374 u16 16) u24 24) u136 136),(R u93 Z1488 93),Z3771,Z5240⟩,⟨Z554,Z1972,Z4154,Z5956⟩,⟨(R Z907 u50 50),Z2255,Z4496,(R (R (R Z6792 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6805 u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,Z930,Z2272,Z4599⟩,⟨⟨(R u100 Z186 100),(R Z7516 u116 116),(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R u88 Z1248 88) u96 96),(R (R (R (R Z2654 u36 36) u50 50) u56 56) u60 60),Z4916⟩,⟨(R u88 Z382 88),(R u93 Z1495 93),Z3797,Z5278⟩,⟨Z560,(R u55 (R u39 Z1980 39) 55),Z4167,(R (R Z5970 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7068 u16 16) u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,(R u109 Z2318 109),Z4742⟩,⟨Z263,Z1347,(R u124 (R (R Z3104 u116 116) u122 122) 124),(R Z4974 u23 23)⟩,⟨Z471,(R u113 (R u65 Z1704 65) 113),Z3975,Z5403⟩,⟨Z611,(R u120 (R u100 Z2073 100) 120),Z4234,Z6208⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7265,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u88 Z1016 88),(R u109 Z2421 109),Z4779⟩,⟨Z294,Z1407,Z3422,(R Z5102 u23 23)⟩,⟨Z500,(R u100 Z1801 100),Z4029,(R Z5512 u23 23)⟩,⟨(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),Z2151,(R Z4314 u23 23),(R (R Z6321 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7436 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u54 Z1114 54),(R Z2487 u80 80),Z4829⟩,⟨Z343,(R u124 Z1448 124),Z3704,Z5201⟩,⟨Z539,(R u45 (R u39 Z1873 39) 45),Z4099,Z5633⟩,⟨Z830,(R u59 Z2205 59),Z4434,(R Z6632 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6817 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u124 (R u100 Z2282 100) 124),Z4604⟩,⟨⟨(R u1 Z200 1),(R Z7582 u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u93 Z1286 93),(R u120 (R u88 Z2886 88) 120),Z4932⟩,⟨(R u88 Z398 88),(R u93 Z1534 93),Z3811,Z5293⟩,⟨Z569,(R u55 (R u39 Z1993 39) 55),Z4172,Z5992⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,(R u109 Z2323 109),Z4751⟩,⟨Z277,(R Z1357 u122 122),Z3317,Z5024⟩,⟨Z476,(R (R Z1736 u36 36) u50 50),Z3986,(R Z5426 u23 23)⟩,⟨Z615,Z2083,Z4254,(R (R Z6294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7398 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u88 Z1027 88),(R (R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64) u176 176),Z4800⟩,⟨Z299,(R Z1411 u123 123),Z3505,(R Z5109 u23 23)⟩,⟨Z504,(R u100 Z1848 100),Z4051,(R Z5523 u23 23)⟩,⟨(R Z719 u80 80),(R Z2183 u122 122),Z4350,(R (R (R Z6348 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z146,(R (R Z7445 u16 16) u80 80),Z146,Z146⟩,(R u88 Z1133 88),(R u113 Z2510 113),Z4840⟩,⟨(R Z350 u103 103),(R u124 Z1459 124),Z3727,Z5217⟩,⟨Z544,(R u54 Z1934 54),Z4122,Z5687⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z2238 u123 123),Z4450,(R Z6742 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6873 u64 64) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z960 u51 51),(R u124 Z2287 124),Z4656⟩,⟨⟨(R u65 Z233 65),(R (R Z7722 u64 64) u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u58 Z1317 58),(R (R u58 (R (R Z2970 u50 50) u57 57) 58) u60 60),(R Z4952 u23 23)⟩,⟨(R u65 Z434 65),(R u93 Z1593 93),Z3847,(R Z5327 u23 23)⟩,⟨(R (R Z586 u16 16) u140 140),(R u39 Z2034 39),(R Z4198 u23 23),Z6040⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7188 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z999,(R u109 Z2357 109),Z4761⟩,⟨Z284,(R u59 Z1369 59),Z3321,(R Z5059 u23 23)⟩,⟨Z489,(R u100 Z1753 100),Z4013,Z5449⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2110 109),Z4277,(R (R Z6309 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1065 u23 23) u53 53),Z2472,Z4808⟩,⟨(R u39 Z315 39),(R u32 Z1418 32),Z3632,Z5131⟩,⟨Z509,(R u100 Z1859 100),Z4063,(R Z5553 u23 23)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R Z2187 u122 122),(R Z4385 u23 23),Z6504⟩⟩,⟨⟨⟨Z172,(R (R (R Z7462 u16 16) u80 80) u116 116),Z172,Z172⟩,(R u88 Z1180 88),(R u113 Z2519 113),Z4870⟩,⟨Z357,(R u93 Z1484 93),Z3765,(R Z5229 u23 23)⟩,⟨Z548,(R u54 Z1943 54),(R Z4134 u23 23),Z5802⟩,⟨(R u113 (R u65 Z876 65) 113),Z2243,Z4487,(R (R Z6782 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6935 u16 16) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z980,(R u109 Z2314 109),Z4734⟩,⟨Z259,(R (R Z1328 u30 30) u154 154),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R Z4967 u23 23)⟩,⟨Z460,(R u49 (R u1 Z1678 1) 49),Z3855,Z5358⟩,⟨Z593,(R u120 (R u100 Z2068 100) 120),Z4225,Z6172⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7194 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1009,(R u109 Z2364 109),(R Z4770 u23 23)⟩,⟨Z290,(R (R Z1381 u31 31) u155 155),Z3327,Z5068⟩,⟨Z496,(R u39 Z1783 39),Z4022,Z5488⟩,⟨(R u109 (R u93 Z663 93) 109),Z2136,Z4290,(R (R Z6316 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7416 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1083 93),Z2482,(R Z4819 u23 23)⟩,⟨Z331,(R u32 Z1430 32),Z3639,Z5172⟩,⟨Z518,(R (R u100 Z1867 100) u116 116),Z4087,(R Z5572 u23 23)⟩,⟨(R Z772 u80 80),(R u59 Z2197 59),(R Z4402 u23 23),Z6544⟩⟩,⟨⟨⟨(R u100 Z180 100),Z7490,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 (R u88 Z1237 88) 120),(R (R (R (R (R Z2649 u36 36) u50 50) u51 51) u56 56) u60 60),Z4889⟩,⟨(R (R (R Z377 u16 16) u24 24) u136 136),(R u93 Z1489 93),Z3773,Z5242⟩,⟨Z555,(R Z1973 u118 118),Z4155,Z5960⟩,⟨(R Z908 u50 50),(R (R Z2266 u36 36) u60 60),Z4594,Z6793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6807,(R u1 Z11 1),(R u1 Z11 1)⟩,Z932,(R u124 Z2274 124),Z4601⟩,⟨⟨(R u100 Z187 100),(R Z7521 u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u29 Z1255 29),(R (R Z2731 u118 118) u119 119),(R Z4923 u23 23)⟩,⟨(R u88 Z385 88),(R u93 Z1499 93),Z3799,Z5279⟩,⟨Z562,(R u39 Z1981 39),Z4168,(R (R Z5972 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7069 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R u109 Z2319 109),Z4744⟩,⟨Z264,Z1350,(R u109 (R u93 Z3150 93) 109),Z4986⟩,⟨Z472,(R u113 (R u65 Z1705 65) 113),Z3978,(R Z5418 u23 23)⟩,⟨(R Z612 u80 80),(R u100 Z2074 100),Z4235,Z6256⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7293 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u88 Z1020 88),Z2435,(R Z4785 u23 23)⟩,⟨Z295,(R Z1408 u123 123),Z3489,(R Z5103 u23 23)⟩,⟨Z501,(R Z1817 u103 103),Z4031,(R Z5514 u23 23)⟩,⟨(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R u58 Z2152 58),Z4343,(R (R (R Z6325 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7437 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z4831⟩,⟨Z347,(R u124 Z1449 124),Z3706,Z5203⟩,⟨Z541,(R u109 Z1905 109),Z4102,Z5638⟩,⟨(R u49 (R u1 Z840 1) 49),(R u59 Z2209 59),Z4435,(R (R Z6672 u64 64) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6833 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,Z944,(R u100 Z2283 100),Z4651⟩,⟨⟨(R u1 Z206 1),(R Z7587 u64 64),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u93 Z1287 93),(R u120 (R (R (R Z2887 u116 116) u118 118) u119 119) 120),Z4945⟩,⟨(R Z401 u80 80),(R (R Z1552 u96 96) u126 126),Z3813,Z5298⟩,⟨Z574,(R (R (R u39 Z1999 39) u47 47) u167 167),Z4194,Z6000⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,Z993,(R u109 Z2325 109),(R Z4754 u23 23)⟩,⟨Z281,(R Z1358 u122 122),Z3318,Z5037⟩,⟨Z478,(R u100 Z1749 100),Z3990,Z5434⟩,⟨(R Z616 u80 80),(R u45 Z2084 45),(R Z4258 u23 23),(R (R Z6296 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7400 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u88 Z1032 88),Z2466,Z4804⟩,⟨Z300,(R Z1412 u123 123),Z3521,(R Z5110 u23 23)⟩,⟨Z505,(R u100 Z1849 100),Z4055,(R Z5525 u23 23)⟩,⟨(R Z720 u80 80),Z2184,Z4351,Z6412⟩⟩,⟨⟨⟨Z158,(R (R (R Z7452 u16 16) u64 64) u80 80),Z158,Z158⟩,(R u88 Z1135 88),(R u113 Z2511 113),Z4842⟩,⟨(R Z351 u103 103),(R Z1460 u96 96),Z3729,(R Z5222 u23 23)⟩,⟨Z545,(R u54 Z1936 54),Z4126,Z5688⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2239 u123 123),Z4451,(R (R Z6749 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6886 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z962 u23 23) u51 51),(R u124 (R u100 Z2288 100) 124),Z4673⟩,⟨Z244,(R u58 Z1322 58),(R u63 (R u59 Z3018 59) 63),Z4959⟩,⟨(R u65 Z447 65),(R (R Z1604 u96 96) u127 127),Z3848,(R Z5335 u23 23)⟩,⟨(R (R Z588 u16 16) u140 140),(R u39 Z2039 39),Z4203,Z6064⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7189 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1003,(R u109 Z2359 109),Z4762⟩,⟨Z286,(R u59 Z1370 59),Z3324,Z5060⟩,⟨Z491,Z1756,Z4014,Z5474⟩,⟨(R u45 (R u29 Z637 29) 45),(R u109 Z2116 109),Z4278,(R (R Z6310 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1070 93),Z2473,(R Z4813 u23 23)⟩,⟨(R u39 Z318 39),(R u32 Z1419 32),Z3633,Z5133⟩,⟨Z512,(R u100 Z1862 100),Z4070,(R Z5554 u23 23)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R Z2188 u122 122),(R Z4386 u23 23),(R Z6529 u64 64)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1200 u119 119),(R u113 Z2521 113),Z4871⟩,⟨Z360,(R u93 Z1485 93),Z3767,(R Z5230 u23 23)⟩,⟨Z550,(R (R Z1946 u46 46) u166 166),Z4138,Z5838⟩,⟨Z883,Z2246,Z4494,(R (R Z6785 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6938 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z981,(R u109 Z2315 109),Z4736⟩,⟨Z260,Z1335,(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R Z4970 u23 23)⟩,⟨Z462,(R u49 (R u1 Z1679 1) 49),Z3866,Z5385⟩,⟨Z599,(R u100 Z2069 100),Z4227,(R (R Z6173 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1010 u24 24) u148 148),(R Z2381 u126 126),Z4771⟩,⟨Z291,Z1388,Z3328,Z5083⟩,⟨Z497,(R (R Z1789 u36 36) u51 51),Z4024,Z5489⟩,⟨(R u109 (R u93 Z664 93) 109),(R u58 Z2139 58),Z4293,(R (R Z6317 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1091,(R Z2483 u80 80),(R Z4820 u23 23)⟩,⟨Z332,(R Z1437 u60 60),Z3642,Z5173⟩,⟨Z519,(R (R u100 Z1868 100) u116 116),Z4088,Z5593⟩,⟨(R Z773 u80 80),Z2198,(R Z4403 u23 23),(R Z6548 u116 116)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z7494,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u120 (R u88 Z1240 88) 120),(R (R (R (R Z2650 u50 50) u51 51) u56 56) u60 60),Z4906⟩,⟨(R (R (R Z378 u16 16) u24 24) u136 136),(R u93 Z1490 93),Z3774,Z5249⟩,⟨Z556,(R Z1974 u118 118),Z4162,Z5964⟩,⟨Z926,(R (R Z2267 u36 36) u60 60),Z4595,Z6795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14973 ok14973)
