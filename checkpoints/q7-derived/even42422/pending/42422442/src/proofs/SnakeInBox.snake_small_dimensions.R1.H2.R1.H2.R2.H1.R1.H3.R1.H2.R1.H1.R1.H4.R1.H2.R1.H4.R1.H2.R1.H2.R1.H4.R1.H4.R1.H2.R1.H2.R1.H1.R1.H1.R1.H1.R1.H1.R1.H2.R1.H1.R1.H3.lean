import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s14862 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 108864805060676) (lf 57349) (lf 57349)) (lf 91277957943850287122169870) (lf 1925349) (lf 100067638165556)) (node (lf 9597722763) (lf 35737953558553) (lf 15906676909) (lf 11141341222)) (node (lf 7822230220957885309074) (lf 140750441922748) (lf 3195157) (lf 1107994370387132486)) (node (lf 1279055281468424204) (lf 9002984002601856041108) (lf 3375485) (lf 90169885884436))) (node (node (node (lf 4630618117) (lf 135254426697816) (lf 4630618117) (lf 4630618117)) (lf 167130062790700) (lf 16443580645) (lf 1130511267736879112)) (node (lf 1171471) (lf 1548443) (lf 16577896691) (lf 90170355744804)) (node (lf 118207768879239) (lf 15638143175) (lf 3457325) (lf 90169080578056)) (node (lf 999903581552459926) (lf 8191327264458147414166) (lf 98966247473176) (lf 9003083046053221351444))) (node (node (node (lf 1543577607) (lf 9002902921859335503928) (lf 1543577607) (lf 1543577607)) (lf 134702591025317) (lf 7986798663) (lf 1130531059214909452)) (node (lf 1204243) (lf 4094074909) (lf 135805928259798) (lf 1130531060959739942)) (node (lf 31337759301653) (lf 182526178525196) (lf 3227973) (lf 9445624753240890982408)) (node (lf 126455515504774) (lf 1777817) (lf 117658348077086) (lf 108862657576996))) (node (node (lf 13355901063) (lf 101717107957927) (lf 197919140266084) (lf 747682760227078164)) (node (lf 83418980840614172431630340) (lf 4228243487) (lf 2105537) (lf 1130512370469748792)) (node (lf 119307280490633) (lf 64327135158293) (lf 3514795) (lf 90169483231246)) (node (lf 130303739125901) (lf 1810645) (lf 117659958689846) (lf 13288128560)))) (node (node (node (node (lf 1204357) (lf 130855037943876) (lf 1204357) (lf 1204357)) (lf 105015105872015) (lf 1990891) (lf 105565330604086)) (node (lf 13624270987) (lf 101717107974297) (lf 131407344877742) (lf 16845930564)) (node (lf 1237015) (lf 6778691653) (lf 3490077) (lf 1130533264412213352)) (node (lf 846763051944411276) (lf 48934106488855) (lf 3473789) (lf 107762072190996))) (node (node (node (lf 9463472261) (lf 134156257230956) (lf 9463472261) (lf 9463472261)) (lf 16308936883) (lf 15906676933) (lf 1130534357481406472)) (node (lf 11745222795) (lf 1564827) (lf 2007157) (lf 1130512369127571492)) (node (lf 118209782145171) (lf 14564237449) (lf 3244337) (lf 107761266884616)) (node (lf 1315106070263537668) (lf 1777753) (lf 98966515908636) (lf 101165136543766))) (node (node (node (lf 2617368583) (lf 9003074066341757288518) (lf 2617368583) (lf 2617368583)) (lf 9002857885867424759972) (lf 15638257863) (lf 1130538755796418572)) (node (lf 12013707411) (lf 499741) (lf 135805122822326) (lf 1098969578946330662)) (node (lf 48932092846103) (lf 7449665551) (lf 3457357) (lf 107761535320076)) (node (lf 11745468587) (lf 1810635) (lf 100066161770526) (lf 134151425392676))) (node (node (lf 1188963496369373188) (lf 135802102669479) (lf 1908967) (lf 891797948303196180)) (node (lf 99516339626131) (lf 12953575599) (lf 3350935) (lf 891820488761327684)) (node (lf 972878684850667656) (lf 12544308436063486623764) (lf 3228009) (lf 107761669537806)) (node (lf 130304812884109) (lf 1826975) (lf 1736788) (lf 15972810800)))) (node (node (node (node (lf 80273610948740) (lf 118760544075846) (lf 80273610948740) (lf 80273610948740)) (lf 855780147877691534) (lf 7047258181) (lf 117661971955796)) (node (lf 10537246859) (lf 864792845495992472) (lf 17248919785) (lf 16846225512)) (node (lf 47832447049751) (lf 1630279) (lf 3490079) (lf 1130537662727225452)) (node (lf 1288046537603203086) (lf 65426780905495) (lf 3408255) (lf 130851816718356))) (node (node (node (lf 10000375941) (lf 140753998184566) (lf 10000375941) (lf 10000375941)) (lf 31339638464533) (lf 15369543845) (lf 1130484879725854732)) (node (lf 96217938911371) (lf 1400987) (lf 134706416615636) (lf 1130504672680280102)) (node (lf 6715326495144419672198) (lf 118760544960648) (lf 3391803) (lf 129751499767816)) (node (lf 125356406513796) (lf 189121973354520) (lf 95667980976156) (lf 127553416003606))) (node (node (lf 9597689991) (lf 9002857885867424645268) (lf 16040911015) (lf 1130522263255973902)) (node (lf 14161436819) (lf 12685058221) (lf 208915800096828) (lf 138001863180336)) (node (lf 48932092846089) (lf 14430150867) (lf 3277145) (lf 130851279847436)) (node (lf 1053937981860438154) (lf 1827019) (lf 1409068) (lf 107763280150566))) (node (node (lf 145137145552900) (lf 9076653869361651925158) (lf 15906726091) (lf 1071941933398343700)) (node (lf 117108525703317) (lf 12819226783) (lf 3547567) (lf 1130533261996294212)) (node (lf 221203) (lf 119311307415701) (lf 3457387) (lf 130851414065166)) (node (lf 1062952877763674252) (lf 140752388325592) (lf 105564659515436) (lf 108863999754296)))) (node (node (node (node (lf 2483101701) (lf 135253218738246) (lf 2483101701) (lf 2483101701)) (lf 1071961176664227982) (lf 7852564549) (lf 10402988040)) (node (lf 11610988677) (lf 11584834534455200006170) (lf 17181802728) (lf 16509747227)) (node (lf 87421443301511) (lf 126458200121478) (lf 3326245) (lf 81372987424776)) (node (lf 105014031999119) (lf 135804250415255) (lf 3539327) (lf 9002893894868871446548))) (node (node (node (lf 13221666949) (lf 1153030364848504880) (lf 13221666949) (lf 13221666949)) (lf 101716973740197) (lf 7047274567) (lf 1130504670935449612)) (node (lf 9530605704) (lf 4362575925) (lf 134705476960436) (lf 1130512369261789222)) (node (lf 7896026205551489900678) (lf 15705137290) (lf 3408193) (lf 140746616209416)) (node (lf 1324114369164140550) (lf 14564384921) (lf 105563585773596) (lf 7305658333195195957270))) (node (node (lf 10134610055) (lf 65424767508519) (lf 9076870068535266164902) (lf 1130538755930636302)) (node (lf 46731190542357) (lf 4362592287) (lf 210015311740990) (lf 138004547862576)) (node (lf 119307280507029) (lf 16309182611) (lf 3473755) (lf 9002839847275296391180)) (node (lf 59926672416781) (lf 1728667) (lf 1425454) (lf 130853024677926))) (node (node (lf 1122437) (lf 9076653868811560468630) (lf 9224444023324234301610) (lf 882790749182656534)) (node (lf 99516339626117) (lf 11806492703664705601592) (lf 3260681) (lf 1130533262130511942)) (node (lf 1269899) (lf 134704470204565) (lf 3252619) (lf 8781478919489890746382)) (node (lf 26941189316623) (lf 17181671640) (lf 100067235512366) (lf 130854232637496))))) (node (node (node (node (node (lf 1161938600137375748) (lf 118760409858116) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 96218744414351) (lf 1990885) (lf 105565196386356)) (node (lf 11476770955) (lf 35737953542169) (lf 130307833233580) (lf 16845684774)) (node (lf 7822230218758660702340) (lf 140750441922744) (lf 3424537) (lf 1130538759688732742)) (node (lf 10478020865789331144716) (lf 9003002018649834291348) (lf 3391869) (lf 91269397528596))) (node (node (node (lf 2483200005) (lf 130857453863016) (lf 2483200005) (lf 2483200005)) (lf 3691421747) (lf 15638241477) (lf 1130512367248523272)) (node (lf 3154239499) (lf 2056381) (lf 16443662547) (lf 828752501791981604)) (node (lf 118209782161559) (lf 14564253833) (lf 3457327) (lf 91268592222216)) (node (lf 999903581552459918) (lf 9076798002144061571222) (lf 100065759117336) (lf 90170020102166))) (node (node (node (lf 2617319431) (lf 8707836081472738623544) (lf 2617319431) (lf 2617319431)) (lf 134702591025301) (lf 7986798631) (lf 1130533258238197772)) (node (lf 1543675923) (lf 499765) (lf 135805928259766) (lf 1130533259983028262)) (node (lf 48929945346069) (lf 909383) (lf 3342661) (lf 9445804897225986129928)) (node (lf 126456052375686) (lf 23220338714) (lf 1294366) (lf 118758262374436))) (node (node (lf 13356032135) (lf 105015777091751) (lf 197919140266084) (lf 1130494775867523092)) (node (lf 86321931657363) (lf 516143) (lf 3195139) (lf 1130533261190987832)) (node (lf 119309428007061) (lf 64327403610181) (lf 3195235) (lf 91268994875406)) (node (lf 103915460010125) (lf 1810589) (lf 1490998) (lf 14496235568)))) (node (node (node (node (lf 1138823) (lf 134153572876356) (lf 1138823) (lf 1138823)) (lf 131404458746023) (lf 133056612319460) (lf 116560447045686)) (node (lf 7453250302387237781643) (lf 106115288719513) (lf 16040960233) (lf 13288824902)) (node (lf 30238650343447) (lf 1459221260487139332) (lf 3359007) (lf 1130534363923857512)) (node (lf 990878240020267148) (lf 65426915254295) (lf 3506557) (lf 108861583835156))) (node (node (node (lf 10000343173) (lf 135255768875116) (lf 10000343173) (lf 10000343173)) (lf 12282388627) (lf 15906676901) (lf 1130537656016338952)) (node (lf 10671480967) (lf 2056383) (lf 7852433461) (lf 1071946881670430756)) (node (lf 100615985488007) (lf 15637979273) (lf 3424565) (lf 108860778528776)) (node (lf 99517413499013) (lf 48934106603545) (lf 116558702215196) (lf 107762206408726))) (node (node (node (lf 2617434119) (lf 9445804931310846591046) (lf 2617434119) (lf 2617434119)) (lf 9002857885867424759956) (lf 15638257831) (lf 738675560569667598)) (node (lf 14161191059) (lf 12953559221) (lf 2056435) (lf 1130537658029604902)) (node (lf 31337759285257) (lf 183625824387086) (lf 3457359) (lf 108861046964236)) (node (lf 15772000427) (lf 2056413) (lf 105563719991326) (lf 135250937036836))) (node (node (lf 145136138895364) (lf 135802102669463) (lf 1908965) (lf 1130512368053829652)) (node (lf 117108525670547) (lf 12953575583) (lf 3449251) (lf 1130512371275055172)) (node (lf 972878684850651272) (lf 134704470319301) (lf 3260777) (lf 108861181181966)) (node (lf 846771849111306380) (lf 14967038111) (lf 1753174) (lf 16375513136)))) (node (node (node (node (lf 1089541) (lf 127556637229126) (lf 1089541) (lf 1089541)) (lf 1071961176664260774) (lf 7047258149) (lf 137997836312584)) (node (lf 11610988683) (lf 101717040857240) (lf 15973843176) (lf 15838961772)) (node (lf 87421443301523) (lf 1468229559387742214) (lf 3522847) (lf 1099009161364930670)) (node (lf 1288063580369010710) (lf 12618104419557713788950) (lf 3441023) (lf 134150351650836))) (node (node (node (lf 11074117765) (lf 9002839860469435924516) (lf 11074117765) (lf 11074117765)) (lf 64325255864357) (lf 1892455) (lf 1130485979237498892)) (node (lf 96217938911367) (lf 2056363) (lf 134706416615604) (lf 882796796832153638)) (node (lf 7895918115861830975622) (lf 127556637982856) (lf 3506491) (lf 130851011411976)) (node (lf 1026919682631049348) (lf 14564384981) (lf 98966515908636) (lf 129752439291926))) (node (node (lf 10134560903) (lf 1499191) (lf 16577781959) (lf 1130531059349127182)) (node (lf 7748434236364146507923) (lf 12685058205) (lf 208914994790460) (lf 138001997414448)) (node (lf 10330573028832560988168) (lf 16309199059) (lf 3359067) (lf 135249326424076)) (node (lf 1417261) (lf 2056415) (lf 100067235512366) (lf 108862791794726))) (node (node (lf 10268778631) (lf 9076653869361651925142) (lf 15906726059) (lf 738675561106538518)) (node (lf 99516071190661) (lf 1581121) (lf 3178761) (lf 1071964473856475204)) (node (lf 1286299) (lf 134704738771093) (lf 3285391) (lf 135249460641806)) (node (lf 1062952877763625100) (lf 14899970264) (lf 116559775957036) (lf 118759604551736)))) (node (node (node (node (lf 4630585349) (lf 140750776959046) (lf 4630585349) (lf 4630585349)) (lf 35737416622125) (lf 7852564517) (lf 1130494775062216712)) (node (lf 11611119757) (lf 1564861) (lf 7986913395) (lf 16510050422)) (node (lf 100615985504407) (lf 14564253893) (lf 3162407) (lf 82472499068936)) (node (lf 122606218043535) (lf 122609976533143) (lf 98966247473176) (lf 9002902902068126203924))) (node (node (node (lf 13221798021) (lf 7969876246530466807864) (lf 13221798021) (lf 13221798021)) (lf 103916265447589) (lf 7047274535) (lf 1130512367516958732)) (node (lf 1163404) (lf 4362575917) (lf 2023543) (lf 972868789379727398)) (node (lf 7896026205551422750854) (lf 892997) (lf 3522881) (lf 7305658325498614562824)) (node (lf 100617059360903) (lf 1777877) (lf 116558702215196) (lf 91270471270436))) (node (node (lf 11208351879) (lf 65424633159703) (lf 1908841) (lf 698140415546802196)) (node (lf 46732801155093) (lf 532543) (lf 210014640652350) (lf 138005219033136)) (node (lf 101715094462601) (lf 1089988771796639890) (lf 3490139) (lf 9003074034455920082956)) (node (lf 90673421238059478307651596) (lf 2056395) (lf 100067638165556) (lf 135251071254566))) (node (node (lf 1253513) (lf 1515577) (lf 1941613) (lf 891797948437413910)) (node (lf 117108525670533) (lf 11806492703664705601584) (lf 3293449) (lf 1130534361642156102)) (node (lf 1286173) (lf 9003002018649834406084) (lf 3449251) (lf 9002839848374808018958)) (node (lf 61026184060967) (lf 843877) (lf 105564793733166) (lf 134152767569976))))) (node (node (node (node (node (lf 1106053) (lf 127556503011396) (lf 1106053) (lf 1106053)) (lf 131403384971431) (lf 1925351) (lf 116560312827956)) (node (lf 13624254603) (lf 1405154423445291032) (lf 1957999) (lf 1269808)) (node (lf 7822230220957683957892) (lf 140750441906360) (lf 3375389) (lf 1130533263338471512)) (node (lf 103914386137229) (lf 1761367) (lf 3416479) (lf 9932505108))) (node (node (node (lf 4630683653) (lf 135255500439656) (lf 4630683653) (lf 4630683653)) (lf 12282405043) (lf 15638241445) (lf 1130531058946473992)) (node (lf 3154370575) (lf 1564851) (lf 16577880275) (lf 882795697320525860)) (node (lf 100615985488019) (lf 15637995657) (lf 3178801) (lf 9127198728)) (node (lf 1315106070263595045) (lf 9076770979996205891734) (lf 105563317338136) (lf 91269531746326))) (node (node (node (lf 4764803079) (lf 9003056044246666379320) (lf 4764803079) (lf 4764803079)) (lf 134702322458773) (lf 6912794663) (lf 1130534357749841932)) (node (lf 82814444134824463330082835) (lf 4094009373) (lf 135805928128694) (lf 1071947981182058534)) (node (lf 31337759301641) (lf 581647) (lf 3162439) (lf 9395634188)) (node (lf 1035927981531652230) (lf 1827037) (lf 94568603549726) (lf 127554355527716))) (node (node (lf 1122313) (lf 105015777091735) (lf 24160051302) (lf 828747553519894548)) (node (lf 99516071190675) (lf 516127) (lf 3219847) (lf 1071957876786708536)) (node (lf 972861642219094152) (lf 48933972254741) (lf 3178857) (lf 9529851918)) (node (lf 130304812884133) (lf 14832803997) (lf 117660629778496) (lf 15570108464)))) (node (node (node (node (lf 1204359) (lf 135253084520516) (lf 1204359) (lf 1204359)) (lf 131403384938639) (lf 7315726437) (lf 116561118134336)) (node (lf 1155085) (lf 864792845495992472) (lf 17248936173) (lf 16845946950)) (node (lf 47830836387863) (lf 14295801989) (lf 3408159) (lf 1130538761970434152)) (node (lf 990895282651873428) (lf 47834326425623) (lf 3359103) (lf 118757188632596))) (node (node (node (lf 11074084997) (lf 135255903092846) (lf 11074084997) (lf 11074084997)) (lf 16308953267) (lf 16443547845) (lf 1130538755527983112)) (node (lf 11745222791) (lf 1466539) (lf 13724904574675183108148) (lf 1098968479434702884)) (node (lf 118208171532423) (lf 15638143113) (lf 3424567) (lf 118756383326216)) (node (lf 98967590576260) (lf 1549287205854937112) (lf 1277980) (lf 108861718052886))) (node (node (lf 4764917767) (lf 9002839869819446395028) (lf 16577847527) (lf 1130494775464869902)) (node (lf 12013723795) (lf 12953559213) (lf 2056427) (lf 1107976778201088038)) (node (lf 48929945329673) (lf 5839167571) (lf 3424597) (lf 127552744914956)) (node (lf 11745452171) (lf 1810587) (lf 116558836432926) (lf 11140464678))) (node (node (lf 1188963496369373188) (lf 135801968320663) (lf 1630363545496281130) (lf 972862741596012564)) (node (lf 117110136283283) (lf 12819292335) (lf 3482023) (lf 972885282054144068)) (node (lf 237595) (lf 117112149942421) (lf 3309929) (lf 127552879132686)) (node (lf 1062952877763674276) (lf 17248805081) (lf 98967589650476) (lf 16509747248)))) (node (node (node (node (lf 872488965) (lf 129755660517446) (lf 872488965) (lf 872488965)) (lf 1071952929991475342) (lf 7315693637) (lf 1130480481410842632)) (node (lf 95118293049483) (lf 105565532897432) (lf 17181819116) (lf 16846258284)) (node (lf 100615582834835) (lf 15503909063) (lf 3195173) (lf 1108016360619688046)) (node (lf 1288063580369010702) (lf 135804250415303) (lf 3473791) (lf 135249863294996))) (node (node (node (lf 13221601413) (lf 9445624769733565399078) (lf 13221601413) (lf 13221601413)) (lf 64325255864341) (lf 7449944167) (lf 1130494775330652172)) (node (lf 783713206178758790) (lf 2056347) (lf 134706416484532) (lf 1130511269750145062)) (node (lf 7896026205551489900690) (lf 127557845958792) (lf 3350935) (lf 134149546344456)) (node (lf 1324114369164197927) (lf 14564384981) (lf 100066027552796) (lf 130851950936086))) (node (node (lf 11208302727) (lf 31339772796967) (lf 16577781927) (lf 1130533258372415502)) (node (lf 1220629) (lf 12684992669) (lf 210015311806574) (lf 138003205521456)) (node (lf 84122774184073) (lf 14295916691) (lf 3391835) (lf 140746884644876)) (node (lf 26941055082509) (lf 1826971) (lf 105564793733166) (lf 118758396592166))) (node (node (lf 1122439) (lf 9076626847213796245654) (lf 16040943819) (lf 747682760361295894)) (node (lf 117108257235077) (lf 70922862534705) (lf 3211529) (lf 1130534361507938372)) (node (lf 1302683) (lf 134705007206597) (lf 3482023) (lf 140747018862606)) (node (lf 1433647) (lf 17181688028) (lf 117659287601196) (lf 127555697705016)))) (node (node (node (node (lf 1409392645) (lf 129756868477016) (lf 1409392645) (lf 1409392645)) (lf 167129056133164) (lf 6778560549) (lf 137997836484616)) (node (lf 95118293049477) (lf 1548467) (lf 7852679251) (lf 16846340214)) (node (lf 118208171548823) (lf 15637995717) (lf 3211559) (lf 6124994647185017716744)) (node (lf 855771350710796430) (lf 135804116066455) (lf 117657945423896) (lf 9003074038853966594068))) (node (node (node (lf 1105927) (lf 9002893914660080746552) (lf 1105927) (lf 1105927)) (lf 134702859493557) (lf 7449927751) (lf 972862741059141644)) (node (lf 1163400) (lf 4362575901) (lf 7986667575) (lf 1130522264866586662)) (node (lf 1253401) (lf 565261) (lf 3547567) (lf 7969822176946659196936)) (node (lf 127005875364007) (lf 14564368537) (lf 117658213859356) (lf 11006246948))) (node (node (lf 13355835527) (lf 93696104730989123407855654) (lf 197919140266084) (lf 16845537300)) (node (lf 46732801187861) (lf 4228309023) (lf 2105473) (lf 882806692436803640)) (node (lf 119309428007063) (lf 1744981) (lf 3539291) (lf 9002677718788222386190)) (node (lf 95119232770189) (lf 1663131) (lf 116560312827956) (lf 12348489776))) (node (node (lf 1138699) (lf 35737953558581) (lf 892973) (lf 1130512368188047382)) (node (lf 117110136348821) (lf 106115624304824) (lf 3326217) (lf 1098987171132375110)) (node (lf 1279038238836817932) (lf 8117540287063797563540) (lf 3187075) (lf 9003074035555431710734)) (node (lf 61026184060943) (lf 1594336947366314084) (lf 116559910174766) (lf 135252279214136))))) (node (node (node (node (node (lf 1138821) (lf 129755526299716) (lf 1138821) (lf 1138821)) (lf 131403384971407) (lf 1990887) (lf 117659824472116)) (node (lf 11476787339) (lf 106115288719541) (lf 909359) (lf 13154607172)) (node (lf 7822230220957885309060) (lf 1613893) (lf 3391773) (lf 1071975468972752984)) (node (lf 121506572181645) (lf 65426915254343) (lf 3441021) (lf 101165002326036))) (node (node (node (lf 4630814725) (lf 130857722298476) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 16443613413) (lf 1130533257969762312)) (node (lf 10671480971) (lf 1564843) (lf 9224480056519836713138) (lf 891802896575283236)) (node (lf 118208171532435) (lf 15638143173) (lf 3211569) (lf 101164197019656)) (node (lf 1315106069726666756) (lf 9076798002144061472918) (lf 86871887822876) (lf 10066722838))) (node (node (node (lf 1543626759) (lf 9003074065242245660740) (lf 1543626759) (lf 1543626759)) (lf 6936804533563976614036) (lf 16040927463) (lf 1130537656284774412)) (node (lf 10134659219) (lf 499757) (lf 1112522164304265398) (lf 1130534359494672422)) (node (lf 48929945346057) (lf 909327) (lf 3293511) (lf 101164465455116)) (node (lf 3154485291) (lf 1810643) (lf 98966650126366) (lf 130852890460196))) (node (node (lf 1188963496369373188) (lf 101717107859607) (lf 24160051300) (lf 882790749048438804)) (node (lf 117108257235091) (lf 12953575607) (lf 3260675) (lf 1130534360702631992)) (node (lf 972878684850667668) (lf 64327135043605) (lf 3211625) (lf 101164599672846)) (node (lf 130303739076749) (lf 1827031) (lf 1572928) (lf 15838576688)))) (node (node (node (node (lf 1204363) (lf 140750642741316) (lf 1204363) (lf 1204363)) (lf 131404458745999) (lf 7852597349) (lf 117660629778496)) (node (lf 3020136461) (lf 105565532897460) (lf 17248936169) (lf 15570526312)) (node (lf 47832447000599) (lf 125358554259588) (lf 3440927) (lf 1130534364192292972)) (node (lf 990895282651873420) (lf 65426781003799) (lf 3383707) (lf 129752305074196))) (node (node (node (lf 13221568645) (lf 135256305746036) (lf 13221568645) (lf 13221568645)) (lf 1482805) (lf 16443547813) (lf 1130481581190922252)) (node (lf 11745353871) (lf 2056371) (lf 134706483601589) (lf 137999849750566)) (node (lf 118209782210711) (lf 127557845958852) (lf 3277113) (lf 127552476479496)) (node (lf 125355869642884) (lf 189121973370904) (lf 94568469331996) (lf 118757322850326))) (node (node (lf 4765048839) (lf 9002857884217955877012) (lf 16040911047) (lf 1130512367651176462)) (node (lf 14161207443) (lf 12953559197) (lf 208915800162364) (lf 138001057775664)) (node (lf 48932092846101) (lf 5704933395) (lf 3424599) (lf 129751768203276)) (node (lf 15772016811) (lf 1827027) (lf 117658348077086) (lf 101166210285606))) (node (node (lf 145137145552902) (lf 7010591510958326464662) (lf 16040960235) (lf 1130533258775068692)) (node (lf 99516339658901) (lf 12819292319) (lf 3514795) (lf 1130531062973005892)) (node (lf 253979) (lf 134704738771141) (lf 3342697) (lf 129751902421006)) (node (lf 1062944631225090188) (lf 17248788697) (lf 100067101294636) (lf 107764488110136)))) (node (node (node (node (lf 1409359877) (lf 130855172161606) (lf 1409359877) (lf 1409359877)) (lf 1071961176664260750) (lf 7315693605) (lf 1130484879457419272)) (node (lf 10537246853) (lf 105565532881048) (lf 17181819112) (lf 15973179502)) (node (lf 118207768879251) (lf 14430036103) (lf 3309861) (lf 1130538762373087342)) (node (lf 10551816850382935736334) (lf 119311441649815) (lf 3506559) (lf 140747421515796))) (node (node (node (lf 11074183301) (lf 9445804913718660546598) (lf 11074183301) (lf 11074183301)) (lf 93091568025198314593337364) (lf 7986815079) (lf 137998104920076)) (node (lf 9597722761) (lf 9224227824150015983770) (lf 1103514964915290292) (lf 891803996086911014)) (node (lf 7896026202252887867526) (lf 127557845942408) (lf 3375425) (lf 135249057988616)) (node (lf 1324114368627269638) (lf 1777879) (lf 7822284264148849655836) (lf 135249997512726))) (node (node (lf 13355786375) (lf 31339772698647) (lf 15503777959) (lf 1130534357884059662)) (node (lf 29139004497941) (lf 4362592303) (lf 210015311806526) (lf 138004279394352)) (node (lf 101715094462613) (lf 14430134419) (lf 3440987) (lf 7969822179145682452492)) (node (lf 59926672416805) (lf 2056403) (lf 117659421818926) (lf 129753513033766))) (node (node (lf 10268778629) (lf 9076653869361651826838) (lf 16040943787) (lf 1130494776001740822)) (node (lf 117110136316053) (lf 96718788228421268288241712) (lf 3227913) (lf 1130531063107223622)) (node (lf 1269907) (lf 121510330671253) (lf 3195253) (lf 7305739393590442262542)) (node (lf 26941189349415) (lf 17181688024) (lf 98967723868206) (lf 129754720993336)))) (node (node (node (node (lf 2483134469) (lf 130856380121176) (lf 2483134469) (lf 2483134469)) (lf 167130062790702) (lf 15906709733) (lf 1130504670667014152)) (node (lf 774704907278172292) (lf 1548459) (lf 7852679219) (lf 747687708499165220)) (node (lf 100615582834823) (lf 13356277897) (lf 3309863) (lf 7305586267904576503816)) (node (lf 999886538786652302) (lf 9076798002144061571270) (lf 1245208) (lf 9445795896623801139220))) (node (node (node (lf 1006706695) (lf 8781541992974418231352) (lf 1006706695) (lf 1006706695)) (lf 101716973625493) (lf 7449927719) (lf 1130522263121756172)) (node (lf 1147016) (lf 532541) (lf 135805995245751) (lf 1044926383417786406)) (node (lf 13745439023113) (lf 892941) (lf 3195205) (lf 9002893888271801679880)) (node (lf 100067236438150) (lf 14564368537) (lf 105563719991326) (lf 107763145932836))) (node (node (lf 11208417415) (lf 93696104730989123407855638) (lf 197919140266084) (lf 738675560972320788)) (node (lf 83418980732527781374738436) (lf 516151) (lf 1056833) (lf 891813891691561016)) (node (lf 101715094446217) (lf 64327135158341) (lf 3318163) (lf 9445408583757311688718)) (node (lf 130303739125925) (lf 9224371956932425629850) (lf 1474612) (lf 13153894448))) (node (node (lf 1006739467) (lf 31339772813337) (lf 15906726061) (lf 1130533258909286422)) (node (lf 7822122132367603810436) (lf 1153027620231151800) (lf 3522835) (lf 1130537660177088582)) (node (lf 1279055281468424212) (lf 9003002018649834406036) (lf 3219847) (lf 82473304375316)) (node (lf 61026049777679) (lf 1892581) (lf 117659421818926) (lf 140749837434936))))))
set_option maxRecDepth 524288 in
private def p14862 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1182482c56d08c9240e1e783f2920300b40f748ff8896109447ec1c3038206c429981ae91f710c40d8488f886206ba439c88503511516013830b03520d742a247c58876223a3ddc20d08a207123b0c0c71152148a2aec20d0ab915ee026857a88e71eec3b041e183c211cc04142ff85ce0bfa0e7c1cf08151eee1a287ba8f7b0de41874083810607423ddc7c10f76015443947bb8ec20d143dd88fb0f7a119c3e248fb864a1f022f0c44f0631096e12d838b0bc1223e447858e88cf163c29d846681db03b4069452f88320c2a001c52f000523de167818c91d30bac0ce48dd844e034a466c22b01a50f461e883f288cf1594232c46707f61192463c3e9033d1aa635386a907bd22764348890911f2274448488b810a223a2c7c04911d1161621d81b68aeb0244008457189c20c0a2b0c2ef0abf0fa4428418b87c6062a2aec4510381156e21d88c68ab310ec47b45578876222a29ec03f11d114d602188cc8707013c1c1419582de06520c0c16d0301060e0b6818282fb05b40be419782de065a0c9c16f032506460b78190818b14f406245138a7a144a27fc56109fd13f629a84fc8a8f157c2a3446d8aea11b22a4c5750a91139e2c284e68533161414c45318b1e14c2236c57108d90f0e2ae83c28aab155c1e145538ab20f0a298c553078513fe2ad83c289cf15541e142998a620a62062c4ff0189000e2738002918705cc46e43b38766230a468c04f11a10d4e265835281a705dc069418982e606220c5c173031511e62668478833f05d40cf419d82ea0672479c2c9099d09b602f826c919f017c467411382260042454c0a7002107ce21d887b037107be0f7829f03e5227e02b831884170f0c14c820b0ab521660f482b68ae70094479451b8872146c2b988bc8a670bb442c420b8ac214ca102c05511521144102820b113d151611781028a37146c2a281b90626094c1c28136913f070c130c261056d222e44581fb113d23e622684c091ef07ec450487b913a118a136c26d10f523d6134829491e7104427d488388aa09a444148f180c221ca1bbc06310e50db61bb836c91df103c23148ed802e0534036457b87120c4a2a7c3c30a9e15ec2ab48eb84ce152a474c43b1199239e02e831891cb104421a846091b7115446d456f89fa15bc23048e38ade13f22bec57d0439238600780b491bf0b44127438384ae23421c0c381078e0e0a46ec3e5031515fe0db821f0afb15f428d426b84d604d22b1c38509890ff62bf856307f901c6007809e80df01bc000807091b709a40e148d980360c2a451c5070a1914fe451853e91af061408248d580360d8a469c44304b606e2468c4450371233e225888c915b051412b88ad00dd23360fc81b6888311041c383129197102424448c983f606da1d3c40909610d8e20c836306150e961d283cf074d13ee1b2830a84ef157c27d427584ea0a9413b48c784b206e444e8464918b0024002813084a30014099424d84a20a7412648c387c223061f383f28a97018c2a5413982721e1c0a687f28273052c0a8878c826b04e40068134917f22fc3c687f302821eba45fc8bf0f0e05243bf48bf829e050c3d444b987c20eec1f944b58972100c25a45218aea148245ec43908c50db61b683de8967128425941a385420a6c1f481a291770bbc17881c484df0bb41374523818e04ca100c523040115be29a856e9173031c08144c988de120a262c4c5080e1322067c175019e0f7a45bc45503890fe61f0830e87ef0fe41e283f684bf097c2c9852d8af614b245ac26b0741063e0b9818e894f0fa41f9435386a6129a2bbc57f0aed22ce02783129163089415b48af88a2102a456c1b9115714ec27948a988a2229e02a81c0914b01ac28ac515114715fc27a45798ad214a62bc85289143118444fc1b7113b14ec2b2457d8afa149244dc06b113315142be84f2912f161c2a6c57b0a99129620584cb094a0f7a44ac57d0a89128e26584a307bd224e1188413004606a2448c41108c5215606380fe85bb0bbc42a410b82de0b74085819289cb05bc17080a503290686163847d09a1041e0ba81a0820304040048106860b00b4217824103610c0e182829b0605138e00184e509c5223e23a83388a0715ec281488d84ce070a445c43508c90dd620981a686d70dac1ba83de9113003c09945738afa1592297c5730a5d221e214830e8a0315fc28048858afe1452441c4a1098d0a4611782909103032415b4519806e091408144e989d21462045c179011515462b9855090ff113c22b821290fb121410b487b88aa070a43cc0cd026103ee063813081d703ec075801081eb039c07a801090ef072410b487588a60c62439c457063121c6167830090db05cc436486f8afe14fa2a5c457038513b6276854a89d713ac2a7486d859e063a435c11d02d121a629f857f0acd14ae295857b0b0d219e0e4821289870ffc261486589de162a431c58d0b0121860e481f090bf14e4283c5850a0d033e06781a090bb0d341c9485b81aa12a41bf4859844a215e0e482d1056d05fe0b6817e81df0b4c077818c90ab05d408d81a08a7715f428d42f78b320bdc278c4f10a75148e26c85950aea148a429c0c7002121460ba81a28b0716142c1484f8a6e142e2c7850a909b165c288c5610a2116362c7858c85fb0b2c17e450983920b440f644ef89de14220c6c1730319) (ReplayFast.packedGroup 6 0x10c2c24467885607940d7443790de22142a243f180721ef212bc027083a0c2a0f9c25703e50f7602c80b487b310442ac426984d2186403a866c872b009c20e81a684d30e5434b826909161a4a1cac26906421a4c24883d5079a0fc2118c41d046109a6134868e8523010c2ac426987b21b1423383dd000a00d4018803309421a1429e88c50c96104425b88e511221aac338843704621c543728269116e07d41ca85410a8614a427e84e9043e01bc0d482f3027a0a421cac8e506ce15cc38983950dd912de00281750ace15b4437888504ee0c2c035806f008204f425b865b0d46266c33244b7896e19ca325c1750d4a199c20986f3086a11842b3856d110a09dc449806f00ce1b7409e86a30cf114f603280bc896f036c0d444a18d8a0f74018800508ce0f64250806b00de010c020813d0cc219d44cd814d0d75128636283dd006600c401a846707b209dc2b684b70942145e0218928894309dc2b684f510de1a4c35986bf0cc211bc227836711221b2421b84270d9a128420544b78d4a1a7c208893e87bb0f644da84670d8a05cc0bc809f03a60f741ba851704ee01ac021868087bb1a4c0bc8173013e079c4da86a10d3e010c03584f30a7614f41ee858488cf0f64362869302e605e40098019137626d404f81d303ce1a7c233857907bb192c0fa898a87b31b14032869307b2004c00d8019002e05cc0bc809f03ce1a9432f8429061e0dc419a43d9896e0f6427a888287b31a4c1ee817307aa0f341ec8179110a19a4343809f03a6079c1ba89bd0d5119a6032869307ba05cc1ea83cd07b205e4214830f013e0cd41b781d303ce0dd435486ad008a10e42078922896f00cc018803502ea12dc27a806b00de01140218041027a1ba433486a70d6e19ec20882310d461b7a25bc9a3110a21bc349841106160d744de86690d4e0d9c0d486fd045e036c213806f096e09dc250856d0e0210dc44849bd808a01ac13b856d137126ee0b98179137526e621c88908c9705cc0bc89b90c9526ee00980190d4226e60f3809e8d8b019405f4535888a14d235fc6bf0d8a239435949b7806626da0b3c12302cd26de21581e7035d14fe29f88ec936b05dc0bc80630021229620e8027114a069a4d9c14500dd24a621d8928931701744c549b1800a02d24d7c05b016926b616484d0935713944d4c84f05f124560318914934f24cc293c527043915f60fd857d119126960a383891131241e4998413120d261617982968d2f1a2c1a186968433036c10c466d80f22612332c66d02a21992383c93b11911bb638388e50dd9267e44d899e93471ba449586a493431024241492b808a24aa441c06b008a1a2a1cac3951105267e0228312933b11bc457499b82ee05d41cb813288c710dc2314999835607aa4cbc045132b05440364993880a120a033c041027e019a4c8c53f00d523160bc8175041a02d2293c8850a4d1a8e13388c48ce705dc0ba813d029604fc351867304ce04c24c7c1fd0439263622581c0931705e40ba80b493130af44c3c2d905f126160bb81790021260e08681909303023c0c0497f824e04b400843b586a20ed41be41cd839a085a097c2ef07d604bc083497d866e0cc4224831882370bbc08d819c92f70fac08e819e92f30bbc095819c912f11a418a832e89a70ffc20284830925086625584d3112e08621b4c471067108661a683ab06d1076e15d821b03b5085610c82a70429230e07888c283b7071c0ed4977869a14c2077c3e301dd25d61f383b907e5065e17284bd032d161e02d81be8a9b15342c3497385ca13624b8c26700be03ea0cbc11109b621340cb487d814221f24b7c4ef030508de255823692db0f9c1fa454d8a9a0da223fc48108fe102a4b5c2c30956133a4b4c0990126004227fc4ff0b1508de1618237099d259e1f1818c92c70b544b1496586aa034a4b1c3e310d92586052819692bf10ac0d8495d859a254212ec1f704b9090e12184b485bb0fa416e494b85e2252a4adc2e509ae2566426819492af121c26c452b81ae05fa11bc52b046d255612782ad03d90c1e18380d506f903f607e818c92a713fc2cb495185d20c024a7c3e311ed253625e84d6929702bc2af486d8136063a17ec2e7050e0bf21b9c373096906b601b81ac8f73042425d82728e770f8c436471f87c6063a38ec7b90e3e013c026871c8e3f1ee439d804b0e3d1ee60208043008a1ee244cc043088a01b444c8312929300b40d74231829608c428a806e830f00c40828173030e0f7a429c05910a5251e22281b692272294489494584ee01ba3ddc05b0f75250e1b9851891c30164470813a9283006445289328a5f104c230436786ce14ba2aec05b0ab924fe21d8462927b005c27d493b8a3e09dc03549398a2a06a248ec0371239151620e854491af00c446b48fd886200ec47e4937838214cc0e1488d80be223249ac037085e09140d8439b87360c62499c413122524c6218803b061d24be482806e925b01ac482c277120924ae21c80191253104c491492788ee0742492c03f00d5248e2b7806a92430544037491f807623fa464c43f11912476212891b847e06c248cc06b115606da48bc05f11fd245622b81c09227007c0ea81a68463009411881a8922310bc0d8487390e6159a2bcc21d0af21192487c3c50745243616888609217045c0694909884a06ba483c8850ace)) (q (ReplayFast.packedGroup 6 0x120e2668482809b0134344437b912a14ec46884bd1165013619d804c835b1c144db84b6809b013418881ad08b60cba0d6c04d06220cf4197837b03590136026833d06f606b4384437b899a132c4db842b02c21902026c04d07760dec19e89b90cfe10921bdc4cb0da90136462893507ae0f2c02683bb06f5109638889b70c8d0586234840a809b231419d833d02c201320d6c425099a132c0d6422786861c3a0b0c425099a132c0b089b7035b0d0c387844708150586321848b01370d0c322404d86760cf404d8935006e0c44197833302c206b411388550c5e18e432386410c66106402681f30686150c31a855d0c8918be4db86948a870d143174227926a00dc11341ad879606b42a1810081370c44434823f085606b4321832f02c6026c080422785460f2c03a82270122063a462c33b067a18c633789b70c610bd617a85e690d300dc48d46578686195a36bc2070862115436086d709f9174e314861b05660aac10985d30c39081e21282068ba707ec2e9467f90d20d9a22ac4cd099623121ccc6e310561c4423285670ada21bc13b88d513661c1433f839908a9091612281b288ab132c22a84c09143118447189488ac713cc44a856311651b5e328844f0e16074c021857d0dad081e26684cb040d05660638159026d1b2e00a80170c61149610e85250a5214ec2b4858508be103c36546d5885e12c2328c4cd099610c420541f98d7a1b542c78650834f075c0d34049809207e421d88a092e30fa4175810692b3006c20a830a85ef075c17b470184821c024abc2530a7623424aac01500d5253600c806a9293010c03548b3888a22ca4a3c68f1146064a2a6c96b09561532494c05b1319249e00c899687370b8c4ab42b180c20e6a150c2b104d211ec15081f08a37013c28d476180b21d82076c30d01da0042479c2bd11e5244615583de9217027c00780fe91f7002c002809e91e71afc0c0457f81ca15fa216c42d061d239643281a083cf0b640f348d783fa091a462c457081509b6136839e84930a9414d824886ab010c2ad4353877e0cd2076c35501d908a6114835288f305d423c443f83f610fa339c2bd0301120e21584828aff0d5c4624427896219ca1d3c427074e120a21fc43f0afd1a0625e860e8497100c4d0422785a619c4340824a81db089c07648cb88562522462c227121522de1ff8992895f04d40694353895e0d4a456c24d04960b440d7489f895e0dfa33ac0310ce9224e16889548cc310a4330467b844e093a11dc2d90cf508e611d8238912310b4258488f855a0a7c1274883844e0394069487d8ce20ada436c1fd03f21f62203c40707fe12c2431c46b061d1ef62c181a08cbf002c32f41198b1a142c0e482ed0231134616485070b061864268808d0f79136e43184d082a704340a942f780da14540d3425f85ee18f2088c11104bd0b7e16f84da846b0bb411a485f81b21e5a42ec2bf09a1129622984a490af101c46547cd800e003c08147bd88f607ba085c2e502151a4e17688668b330b6c34940dd81ba21944b544f1859213c227dc2830d7e13ea278c5910b3205fc27847b985d61d7e1668300840f1124205417f859205fa043c207010d097e16f84bd04be18f238ac1ed0066150211ac50b0b1a1a14156811882ff141c2c1817f046a23ca06ec2c101ba05fa11bc0dd046d046617281188e2700ec47d470180662442362c6c50a6d1b361728192848f0b940ca402d8d9a00b4123410b85f2213c08546fd862a0cd2263c42508420932202c409080a131a349c69309b11bce4b986ed85ca2562366c2470d9a06ba26dc4bd09b509be101826e825704ac09280108dcb1b9402f82108ccb132c33246e9806200cc12646e5842e084422881c2810f021c49346df85760bea36ec40109611a16172850b0b1a1a12366c247085e092a23cc22508f11b2601580fe8d8b163426b46bf90be0be235dc46909251ade15e850f81b205fa0a9c1530a1d1a3e164817e8a070b94347897282a7140c0a946b3820e016442846ad8b02163431e41ff8f9a1d940ff87e88d5707ec416413180a604c2354c2ad03d51a9e086875e8d4b014c09b46a380aa070a350c3ab10b91a7e19f84d0825b04b40cf437d806a0df234bc05100b20592349c4f10b311a3e42681928d0b135c3dc8192823325cc43e81948227046408940b382ee089c42b40b1816602c20e0c05f03811a0607480f9002119ee42781948cf30ab414f8248816302c4008467581ca0042067c107019e04da339c249049600dc0d74671844e0042336c035066d19a601989088ccf016c0e1466584520ada330c035061d197e0078136834b22140d243e5866e227c19741bf80aa06fa11cc239056d03ae1f280ea89e313c417c452185b2065223cc2ef056d076e29081da8397072c23c40fd85a603f232dc2d30319192e02189948a57010c4564463881e118a10cc2c30431019e00b806689f70b042954171804a13ea062c171018918fe16289808c7b0b7c4a64619859206022c2c04f128d0d9e01283668737113c1cd455982ae25c22a1c2d510d903f61f280fc8a8310940d8453d85d6157a0d9c42b03650fc621683f089fb00ec44744e985ca142c2c684d7032612ec08483a281d706340c7808101d5135e17284d6896f18fc31e83de83cf04340c941b38066079c0d940718062061403888d68943) (q (ReplayFast.packedGroup 6 0xfa42af8853020d153e28385830d1e216c267454d919e23ac19741bf84ce06fa0f2c1df03ca0ada2a1c019133d14fe040803110a514ae42883658536063a01fc41d06ca00fa238c471010a0ce2292c43b0086104c00c8525037214ac036827f10e624fa295c4130add149621d841310f513de01b88fe89b714fc49e44a580320104036449b8b0216341cd4437818e0554015843682170a0408544838056014c06381370766040a236c0431299118e3de853888b30a0c0f3445581b205f20eac1d5134d113e04b8574889b167c120c5df0506179a113c241044d1106215899c84a30024128442f87362134272441784f608d208dc0af02350bde15e82f687fb0f2c1e983f483ff02840ff43db87221f820ffc86d03fd0f6640c83d7868620b21ccc28b0ae1036e1a680db0a990e1e2a786a0850f0b2c143437b89b625ca162c08d01750ace19e833b0e9d076616281d9030107b600082b3054607b20f3c1e7109e261a17fc07b01790a1e14382fe86c70f9c1cf436187ce0e820d3c417034d09c6138868e86ab239431f430b85960c0217bc2db05f10ad619f880684e321944d64263805219b2130c41705ed096613182608483036c06b85aa844f17742d480d90b35081e167895083fb07f43d6838b103107f61c483870f6d07e61a2877282c30f841f9409b882622f2026c4450a5500fe013830a8003000401f832906c500fe00084310136058443481f9007e1b5c000865108661bdc33584470896005c36986fb009a1ae201fc1f9000210c40b088690e26090404d8651086613f40e984cd099600fc37f866b081e005c369829108c21ae42b4856d115e14a413b86fb043a263c03381f50c9e19f41338586807f000421884550d0600040fc843108aa0f4c1e584cd07b60ad4252803f00860d820fcc001013613f40e986510c46081c227861d0c4a18a4319857882c3026c0008651086213341ed82b507a60aac1e582af02c2188c30f8455094a113c30d82710c5a09642e9416181360004328816108ae1a320b0c09b000213f40e9865102c21b5c37b86d30d72111c021857d0df5058604d803f000219442198161136e07e431d86d30dc21ae400a85430086156c0fd8703089a1bea0fcc45b0002194421984fd03a610c401d84cd07b60ad41e983cb094a113c1aa81f90d9e1b9c02686b083f307e435786c708ca15e42b681fd04ee193403789b3027a052c0a886770cc61af41cb876083f3010c2ad86db0afa1c5a0b0c00109fa074c32886f90db21b0c22780430afa1c3a04dc001013613342658431115e00fc1a1870f136e02fa04dc0010ca2026c0fc8045007e0584223844d0e121b0438689b706aa01ac1bd84f282c3000421884cd09960d0c0b0870a83f3189422383d6813707e41eb845b062200043288459007e01141cc83d900d6005404d89b7044d0f6627989570ac50e661a186c683f3116c01f80010ca211340fc804507321b0c4db835512590e6600080450ca2113401f836186c224144a4436188b60004218801706aa26dc415866f0ab621a43714355800210c400a86cb10d20d520fcc0010ca21134242803f08661c4c11784fd03a610c4309861d0c3618b4027855b0c3e0904434862b0c2e126c231840f0a4a159c0fb857707fa12b41b0846d0aa500fe000865108f600fc21781f90732188c0008651007e10bc0fc8625081a10cc18884410c360f6422684610c5a0dec2b24441807e07e40008431099a132c45783d683f310bc00084fd08f60acc15181f10ca213dc2418451016e07e432786f70da61ae4206804883f3120c00084fd08f60acc15181f1016e19442268451085e10cc1a2864d0cb2194c027840d08c2159429d8895065211040fc4483800213f423d82b3054607c424180b70849120e27b84830df513de18f8000890711ec00084fd05660a8c0f88001063e0d1c05b864e885f000401f8651040e111c19583d8884b0d1432b43d98c460f5e1a1862886c70f4c1e583f2807f11ec01f836286ab190431a864906aa18e21b1c0010ca20d8c1038399889e124a1b1c0010ca211a40328334835b0eec498403f800219440d68451064e24c41b8803e835b00041938642807f1a44341865d081a005c14840018c8e18bc1038001035a1bc4384801b082200fc36182918876228201fc1ad0996133431782910e1e113c205842f0e220004378801b040e1c2448a855d03ea1b6432a803f00d613d427b827710de14a42b688d506ce087c23187050cde0bcc415839902c623d2148c1ad0c5e081c2428492835b18bc1038001099626dc215848308fe115422781ad067a190432286370c6a104414841ad8c5e10ac22a820700021bbc0d686d10d6a010c2ab404d83f6150a000c04d0002081c375836306761be21b1c04d040e1bac4db833d0c75000631786470cfe00043138621136e0cf430a4001800206b434a84cd099626dc215840b089e0cf432241ad899a132c37886f50856113c205400180021bc4215848308aa1b440e986b503f615e2000c43508220c8c22e856710de0cf40d685730002109449a8630835b0f6c1e983cb07ae06b2000c435082211742b3886f067a0d8c0008695136e10ac22a863707b218d233fc6470e121bbc4db833d0c81191e19d86888c8711ec249463383ea07ec48a861a8c5f013434645438086246225bc89d06c5) (ReplayFast.packedGroup 6 0x8e02a898d08961a8c176802b002a2034139822b00220c9440c83450ee6020419e8752802b008c412801506561cda011c0230f96005439b8049103210e41a28773016e1fb448387528047008c0d88049103210e400a87370652208403787b70af6151c2b688ee80df005439b804910321a6c029806f0fb6161c22883d680df005439b8023018e0554037882f081e014c024851b103101be1bc85188093005418f8736802b0124412846d00460124412809b0f9624743fe869b007202c43db85a90fb6031c193882102a21a74061877300b214fc429875301120054037889909e60e1429d88d104a604ec0cd836d1261030e04d87cb0092209434d8023007202c43db85a90fb60c9c410891d0ffa05443f68535128a147a058c02300922094193882101361f2c48e87fd02a20194084816901620e940fe859c8163012418e8824813700ec0118049104a0c9c4108039063a20641f8882f01361ff4211830f06ba233c3db81fd028e129427c85510759026e20d8019124e08cc49c4049809207b43ed4049809209dc2b6802307e220bc207893e8093019c2e987530046026c11f81b3105610343f680490ee624c41b88821018624ba04dc7ed0ffa008c0f1875301361f6c21d85250ba61f2c13b89350161026e04d8819008a25043e5819d00be1edc0a2892e83c7008c0f181ed838a026e031809a83c71ff43ed85250f9624d4417840f03e601243db853f0ee5071640c8343105a15740fc419d8136008c2188869033a1ff20d8c3f1105d0676011819d10420dc4498419d903210e4011815100de09dc1f880b18ada23bc417409b81360c6c4108457125e008c01c8151028e1ff43db80c70ab2099c00888bb038a02c40e6409b8636208422b802301361ff449781470f6e156413382b111761eec428409b863620840a8892e80cf08b43e5403b845a1f6a011c7ed00ce0ca401187cb12620984412806701362064410843900461f2c218803b0f2a0d740ce8305035e06c441781d3045e103c22e85670aca15a42bb88950a5212b42bd849f093a1edc34c8579044207d416b82bf037e1f6c0fb820a833b0d7441288210ffa053c232856b0aa20ec204dc31f00cf09843ca8737002e019c39b87db008624b4412406786921dcc1b28261104a24143ca834300ce01bc40c819d0f6d008e1a4877304c220943ca802303da104c3ed82850e6e149c41584290136159c442893306ea1d4c0e984c903c620b204dc8250a2e026c40c451783da1f6c412851708ae083423784888a4f07b43ed88250046069c44285670a5e10d41b24285904a0a144428567082622f418f8818850b24cc1424517905a10d429744d5834e075c29343498f2a0d2400b84d486930d2426ac737063e0d1440c434984c220943ca892f029604fc3fe87b706921f6c2c7851f04ee25221a4c26711d6017c0e1881908a20d24416426188da07e43ca826100b2014402e805b0f6e1cdc40c87db002e269426a426189aa0c7440c82610f960cac39b869b0b561f6c3ca814d002e1a744d288990f6e0e14021806d09e614ec46882530b0a07d44708199007624242a082d1017e029c0ee887c89ab0c9c410426184c21e521b2c55d105909863f68023064e2084195831d0e6e20640a680450686098426c882c845b1fb40f6c1ed0e6e08b440c8365063e20321b2c3650ee607b439b833d05090d960f68737045a20643e28325104907b61b2882509aa20340f6882d067613621b2c4d5101a10741b244d58032135428b882489ab08b4236c31d103108b6236822d0e6d11b600c84d5068620b423684f5110a069c26cc48b105513564128413045a1cdc1b2c019052108b622283450ee608b44128907050908b61a28773045a0a1605b8752845b0cf4195880c83db11b445584b283c710d41a1892308c22064020856d0f6e09dc29f806f0f2a06760a688f1072e2082061c14d028e1e5429f87b6812b0c9c19d880c80ff067c0ce83c506c9011e0048005026d00760bb89690541000e4a582ed039208440dd822d03da078c15082b7059a179c2e182ed039208440dd81ed012a16b426f82ed0392084443b81bb045a121416c82530a0625cc342859709e2141429b85110c321a3c17b824700fe030c00e8141050a011c00141e385da072410881bb045a07b44b48177056e0b340f184d189be179a0f1c2ed039208440dd81ed012a16b40e482ed10ee121410881bb03da0234116896902ee0adc16681e30c321344282859105da08d426a84d909760b6c13981250b7d07b617681c9042221dc26584cd03da1204457422d85da0a74115822d12d2155a0f9c04b03e5079600081e488b30ae422c44f7800213da2e9c04312a916ae000891e8b53000448b459b800223fa259c0431191108621084b2819f1acc067401f803e244a2c3c65111f908e6000823883ff0f042534111844604420fdc1ff03f515d61e083f683f71d8c3b881fb0ec905760ae82948ae70fa40834441876e0fda16ac2bd0d7e1ada0cbc487014a065a0b9c733013b0d0c395409585da072410b817305aa0adc115822d0882025404e80108ac7112447341939352064a005c00b000a158a2b7c2f1015e06722b1c3e9022602ac0cf42cf859e0f8c38f818d0ab725c429f853c888307242204557839221dc220c21110c211040f544fb85b60ae426f84fa8aa7)))) (q (q (ReplayFast.packedGroup 6 0xb4e40e8731029a1e3a162c05911120f72160c78d0efe051c38c42b580c204ca159c0071361067e03c80750021034e08983c7078a041c0cf82a50156066c33a80d2845723ec04f80f506f9073605481cc81cf08ac073896484bf1b1417b411b890e046a057c1c9015d046e1a6895305bd03ce16d825e815f046c057407380e60042072c0e501e60042148c291017d0ac61c6834a852323ec142c0810169076e4b48901017d071e23e81db034101260e3821b009109fe35681a083b7076c2c44049890e0294024408b87d6022a13bc4e10f7107be4b481ee84e70b242a7426d8a260f0a130c4170b01063e169865b01d2113c0c741ab862206aa119c29704660a520bfc2db09e225cc15f817f05f6143446b42598062242a057c2f1015d095e3408608815f02bc372856e84ab014c05e402b805602fa122c63d0b9106be29b81af0dbd08e6285858d01c508ce17688b0846302a40568010845b06842f6422781420b12110c5330899087e0e6820b817602f4014809e832302840c8419d85260c0a036c42b00d903261c280c881b70eac06d419385b2064a0aac1550905062609e8226811725fc083407f87d6067403f80970122066c4bf819e80ff0fac0ce818900fe25fc0cd808a83130b4c07c818881172144153808b0a550816017830e83e3100c261414f8e2a07c209cc1390e321c9c0a7872c840305dc4404023892e008c24441fd865e00bc19a4039805e00e40b241f9866a218c19841f788ea07ce044833883db07b401dc03b0c1107b601d85a3050618020f2c603095618320f1c3c7121d0486112827881170f2404541178242045a0ecc5cd0956171a08bc1170021040e24d896a800b00340028102838b08ac13c417f857e05fc4c341b7858206020b0c3bd02c106ce30384ab0c2106c6197845307c901be177806f0102157a0d7c5050b0207644d641ab89da0d2a0d4c19b10a106761ab812701d2237208fc115023e113a03fc07f033702ac4544171815625e2064c253019104ee2c8812b8a1a038e4b98347048d032626284bd00290316270875e81870fa41f183f48163143428386b681470afc4c3409b87c60fca04ac1dd047100ee01d827f0502180a01dc5a104fa169201bc037007501f6071844e80df0fa4095810680db07940d740678096234a02ac3430fc101261718200807f0f8c4ba403b85661d2201bc2b30569009e0a481450e5900962a5826c8047125c237849880430edc460401f835619c200ac0230fb6008439b8015101a006c013856d04ee24943b9805b003e0ccc19b84570049009e00f846510490096035804106320e5c3db402380421cdc00a880d0036007c4128411052100863f680210fb6007c4128015101a0cf43e280230ea5008600a880d007e007c41287ed004210e440c8323104210d44168015101a104434d869d08ca159c437888502e20cf43ca8753136e1f2c01383950352095c0e9822f06ba01c410287fd091a20c418182f480430054406833d0ea600841918819068a008e05b877280430054406801f104a00842088461067a1d4c2b3886f0ad214a444287ed10420cbc25b8171105e1e5402a87cb035210dc117807b00521514064854b122a0bb40fa8273130a087a010c015101a008401387530f9626dc01f401f803e1cdc02483a9003e1cdc1928819068620b424783f6803f0054406801f0fb600dc01287950046010c26d841509b1009601287fd003e1f6c48e8066804720b401b80250ffa007c3ed804300461f2c48e879511da13cc29d803a806f208400f87db006e1fb4259882d091602544154037803e1f6c033851f04ee1474437801f0fb600943fe8015101a24743ca8367105e1c042e98752804b007c3ed8043002a203400d869900461f2c012851d0a3e21bc13b85470c9601b4410813d029605143ca87b7018e0c844a18819105e22cc20c88d906be0e1a012c01f0fb6010c00a880d0036264401187cb003e1f6c0218015101a009440c832110422354417805507f610540db80371055015600a880d02e20cec19e8795105609143a9403f867620aa012c01f0fb6010c00a880d0036226c00f87db11a209542c2838300461f2c45980251056122c416803b89661fb2012c043002a203400d869912b20d34012855509ea13ac3258392806f007c3ed848b0d561fb2012c7b7002a203434c834d06121554275839302e21e54012803709c601f405188530ee500961a780c50785008e01d801f80461cdc00a880d003e1e5434d80250ffa08c43e5803f00b6166c01980be807f008c05e402580461cdc46787b700820054406806f003e1e54012806909ea21bc1b3882f00aa1d4c38087cb067600fc415882109160c841ec406f80461cdc00f8795029604fc3fe88cf0f6d015600a833d101901261968820803f007c1c280490ee61574416834306ee2062024c015101a0cec02a401f803e24a448a8048803f007c39b8023864a071200fc015101a008c48e87cb083a233c3db844b0d361a74020806f0ee6199c10187ed04b2007c452875303a602040188185013d01be00a880d119e1edc02087ed114a075c02ac82b068e122c416402380461ff402a88190642208439b8151124213e42a883ae80ab008c39b80450d3607e402d855d09ee20b43e5843d0a85008e02a802b131a008c0638325002202a4024c1f91031) (q (ReplayFast.packedGroup 6 0xcd2052c5e10d760c62047c1b70b3d017e0d7859e804b099c02f8025038501de16d8290804b009403b88cf0df9009603b826700be056c0df808f004a0f141e983d507d604c443c80fb05260a5400782e9059623dc05982b70406082a047c07706a222341ff88eb119e07f4187854c80ef0ddc467833504ce056c0df894b0269012602484df03ca06442d080770b66012426e83f70c0a06ec1db81b280ef012426e860507c60b3c103896d03b217dc0d9834d021a01da024c04909c2023c0ec81910b4202c44a7873b07c6081c00287cd006225b42fb80b5117206cc05286a6816316cc02484e10c0a065c2d0408f8092181408c8277059e16842f682b1045a16cc2c580d9011e25ba024c1e500920b6c08c894b0bee02c42d9896305e901260f281d9024616cc4b185ed021601242fb410b92c608b42c083e302de181408585a112ea25dc0d9410b92c617b416c82bf0216180411682610521065e080885e832306440d983b90515064608c81d90322060c2fb4191832e0e643004119929617dc08c818189c215d208cc1190b66059e1f181fe8233079426f817b03ca0fa405483b912f6047412e80a1090e0e6c1d081ab0b2902c60bd860503ca04042d082d503da0464058412383ca0b640bd8605024604042d086b705aa141413d81ed023208d4058412382f60afc05483e70772097427481910a0a059a08cc1e5057e048c4a581d909be0464282858102cf060419f89ac824707942fb82d70c0a048c0e3816703b1071e16e85a1089a0b520b3c42f0bed048e26f81e4816317dc0f285ed016216cc0c5808d09be071a058c5f703ca17b410d860502f60b1c0ec80b10b4202a409183b902ce067413d84df0976097a163c60505ba168406c8784816302c42fb401f8772059200ec01d003d04b61f580ab025909be156826e8307138406bc57505d2035c0c142c38f5a04fc3c542c1878209fc03d811f01790ae6270849481af035c1dd828b89c20fda10cc3bb07ed035e15c82fd0ae212d410c817b0516040416082c301ae1e4a161c4b50f26036430242c185fa0aee2f484ab0bbd0ae62b8828b0b3d0866270821885630b0c1634219840e0bf42d9857112ba0fdc103828b0b3e16bc23e83b7077616f410c85ba853b11bc45b84888533112426942918576137c23182f884ff01ec05f427181b209c2058c0b109c909f640f8733028e1ed2139c7b5103e05243fc425d878e240a11bc5bf085e17520dbc1b70bcd089e1278225052905860808160842f1ecc10b873084470dbc2164217827e1e3a0e6c7b5027e1e420dbc2810bc505460a887ae835f0b040d7813f029a1eba0d7c72d02861c6a064c5eb0192178a0d6c19b118d06861e483d0833b078c4ba41918b02162c28584ef0a42089c3394183861606720bfc3e90971047e05b821681e31fdc398814b0f1d007e16882b710fa007c04c829d0d5101ce46180f101ce0ef4048811f00e605920b0c297089a04ee0c4878682570cd40d6833282370c143ff411185b6137c47941038102027a079c4cb099a102a071c3e30cb502be0b7839b0b2216542cb84e709da144405740a98152038c2de84df06a9038e05480e301e6252c11140f385ba137c13f860081c702a407180f30576044426f8103077a0f840b083cf011e068423e85890b1615242778341060e060a088c11109ba15d2088c2d9047206ba079c16d0b8e137c16c81af0a16163436684d7071e14c2071c0a90b4e16cc26f811101c616c417682bb02de074c1a4847d0b020dec285858d0a62121426b81cd071e064410540e389be012206ec05d0bc102a605484df0b66181c0b680dd0b8e0b741f4894b0c0205842fb811b0c0903760b6860701ba18141a683c309ce144c2c880e281bb0ef41f08161079e09cc09d40af85be121c05282b081530b6c05485f50b5e137c05785c501ba13c42f983bd07c205841e78273025502be26f82dd07d2252c2f7816101e502a616d80af0152173c0db85bc815302bc11b83bd07c205841fb83cf09ba05fc2d3825d0b6202a4088425d885e169a0bfc2db036e05fc05482b9022a17242c882910a0e160c254837f01aa1a7c0c1417f8b8609cc29c817f0bb108de05784df046e16ec2d3834d12d605bc27f423785b606dc081c16d0b9a0d3427f896a815f02bc1f48161044618442ff84df0205088e1f4816109be0b7415c82230b760bc42da422382da0b7407985f90c160e6c1a6895281e705b415c82db04fa088c25e80f30c7a08dc2c885930bfa0a64296825c822316d41888110869f25a405f41cb8396102a186c4df0c790bee02e81f885e312ac148c6ad099d01de0b7807684ab0bc42de421180a604ca0ddc2c902da143c4bb850481eb238417f40b98156095447440a985da072403d80e7015202e410881bb12d102a605680a900f60efc07a80e704620c344be8381066e048c1da842103c506de03d82ff017e02840468195114606da136c11307b9091604c826c842f0bec0b541cf80f60a4417f4115848a173a073c11501cd06f610b81bd039d0d2e22988e6869306842d740f3857203ca188c27d0b6903ce13e80f2861321fc47343058f2e052c39c426d83920b444cc407784da0b7a039c07700e50bee29f816885ef1224223849885eb0e6c2c8858304590b1e16385ec85e312f42da42e3858e16ba16fc2e112c1) (ReplayFast.packedGroup 6 0x2a6005859e80f722dc12584c080ef0d1c3bb40738e8e0cf43f7401f857606243ae83450f35002e005801f0bd5002e1e08181003e0fdc17f82c109ba028413d807300ee03bc144800b03fe01ec29b80a90b2202bc2e6834d0b4e05b427340af803e06041e083f709ba0b0413d807300ee03bc14482ff014201ec29b86ed01530454054825709ad02a64c4830d0b6901ee285858d048e0452005c3c100f60bfc160807300ee03bc1fb825d04fe06340c0801f01b2002c0e7809903f2017400880e5033a01cc03b83c105820a241fb801f01b203d4005c27f078201ec0c6800b01a601f6017897c80ef0604160828f05ba0f0417f83f7003e03641e0807b031a0acc05a826d01f61a5c03e810480e70f041fb84dd0342097413f807b031a0b0417f8181003e0f840bf80730456026403b846b08d2123c0e580cf051e02a407382310b9602bc2fd40cf87c203dc44f407787c20f0403d818d05fe09fc12e801f02fe0604039822b06a60ddc02e80dd016a1a4c064403f819e005201cc4e1092d007e1e0803f0302007c01c807b02d605a406a81090bce170c2d682d9128d00e603d81c2803f0ecc1e0807b01b6065c00f82dd00ee07c419b8039061d007e1e083b300f6036c00f824307ee055c12e83e707420c5c0cb84bb12ea0f2c26e81a102c602fc0c3800f017a028405a81f501be256c0ec40df8e6a20a43f5833b101624c40ed87c881b70474084827b0302179c07c85c280ef060403b828e819f0f6c3d340c385de049408340c185d604d2038c3e907e901260028329065a0c8c1db83bb0782024424c84dd09c212d414b844d00e2012441e8841067a0d1408f875880e317ac06d860d09f611642dd802b0b9900161dd83c10182001418d83270932138403840198032069c28a894c80e312d43898297089a0aec420822710650016048800507760f0419d80710ae211343f74071817e0a5c14984e105ce0314180887100e2062425a82bb0f31030600283bb0182138425a8499064e0aec19d873e818303041e0844d0e4d03061e08296810f0cec3ef40178642005a002c0df07820eec0028101018202fc2278185017a1f3404384e1019d021e4b183fd092a030c05a8087041e080206fc091018202fc06f80c101c213844a78499017a053c08140e181820f0407040df877612d406083c10066037c070c29701e1037e1db83bb0782138424a8499017a085c06e825100d20552067c297089a1fda060c3bb0652033c19184b505760302067c0b7096a0aec423833d0eb5030642483450ef901a63988017902a011400b806900d6167c06083b701aa13cc29d80bf017a085c0788695119e0d0c3eb88270b0a07dc46881f504a60b141f48199019e0f8c1f781fd0f720572060c0d505a501a640a8045002e035409e83c104fe06340b28069066202f402c84f5084600d40088501061e045c08980c101ce0d7426288e101c2037c4158183045e05ec054825683270af40c941ef89be183a0edc01909a906a600481da80a7014c0cd8210824b0bbc09281a8811311c4044836883d716c413885fc83770f9c1f9825d065e0fe40f8839e80ef0ee40dd8325062e15fc0b181eb01ca0044098827b017e00cc0f7807683d706ec192818c837706ec017819083770ee403d83308323108c0b7404b809615f20b1c07b0766058c017888682c70ee41fb815f89220cda0abc16304ba055c1f383a1062e03940af818d84fe020405e418b8646059e06e80bc82b3239c1bb8214818f00c429f80c700a60ecc01083e310a9055617583e90d6625c40ac879c82a31fcc3d483890fe1015e02b85e0828b0ddc19940f989be0afc0c9409785ee1252017c02f012d03ae05b81ea81d301940d9814502a1038e2148204812f00d405f40918782167a045c0dd0532239a03ec0bf012e02f40b282fb00f901fe02e833280df02fc3308336807706ec05f402b82ce00ac07180e901f201fc0cd81ad00a602f2015c02b0076025c0378091045a0f8c1f4829b0116033c19c8405037d00ee015803b00ca025c03782cf051a02441f1859f031a055446380ab01d6129c1b9824105761fea0aac3e3031a154c0cc80bc807700ac2cf8097059e0f8c0378155051a1c9c0c8803a80570fa41f1871f031614ac14d80a70056154a0aac0b70346231c0aa818c845b0f8c15582a30aa60632113c92b108908860218706823f02dc3bd40fd892e0374199407381fa0ef403988c3051e047a10dc34706861daa105c227052d063e1f1818e840f11f42f841bf802a06fc2f541fd8cbe011c04f40778ba201dc2f34139816e04e20f6c3c5078e22d41cf41e5847626220e6c343068a1de20e5c47f0395020e20480830cc9071e1b588908277040409d414f8ebe0b34153814e83870ee443541bf897a178a0ddc035066506de3fc8733028a1ed2036c22505a20a840e48245121a0bb403681ea83671c9c3f981470f51056625482bb05960a1c09b81590cf506ae16482e2833b220c466828e832f0ee40ce419185060a042ed40ff856603ec07f416f87f20082031c45700c60f9c18c41398a7e04e2029c0530d4a1584099415b84620852098c16b0272167a02fc16500bd048e0e68732823325a40cd80ba821708840474089811202ea07dc00f001a02d206cc07b05fe0f0413f80ad016225f4330803510c6124a058c48f0bc2))) (q (ReplayFast.packedGroup 6 0x3405e80bf0e4a0204131859f01b205344298784801b1f9c00687e1063e021a006c7e7068a1d9405b833f0e890016023801700920014397832906762012002c049081a005c02380910002013405e80bf006600d4006831b000a1eec395871b0e3a1c8c45e80630ac9013602483290646013419d8800809b0ca4024804d006f02dc01b404d868a0cec3b44049808e1cc41948323100e205419e83450e9e02dc3b7404780ca00341db80c8801b005c05e80bf0102000401a80e10066222c048800500920eec1db849909ba0fb41f78047001a02b442b88f906b604841548910808f089400080e1014202d410785c304f200ee25d895a806b005c2494033817a005c1db833300a2029200bc321064e005c016833b104e0d0c40a402d90020d0c4044017865a02f405f808100020384190832d017e02f4193804901220edc015802d100e1f5c40a80170036013c3c7806b0a7e13cc03187b2805b002c19d88010fbe1f4402280190f7e00cc01687ef009a052c3d587610f1100b6343891d006a1e24060813f0f5500ae398833b0e510076069861080270a9417684ae8003252c00982eb00020a2c270875f053a0c2c024400180260bac005859f005605fc000801d017e156c27082b90ebe0c2c1d382bb03121e82000c0130002007627080228003004c05f828b0026156c175853d0002002c2cf802b02fe0fbc18584b500760aec0c483430f35004e000894b005a0fbc01180bd017e011c00e82530186004c04c8053116e00ec14e81c1004613440308343106a1d04110883880c3008c425883700c21d0a029c001005a0fbc01180bf003a030c04c802f017a011c29f83b70056012402986e904f600ec07e8495090a01c403484d10f3d01c60d584d10b32081a029c02d0092007400083cb02ea05fc4a583ef004602fc05e80a7008e066429f80c3006602640298479005e0edc203823d11ce0ccc26384b10812025a029c29f03a2223c04186dc803b000401683ef004602f405f8047033202ac05383b70796002c015894b02ea07f409b80cd00a6012400e849508ee025a029c1e110b1011e01683b70ae60bbc064403b80460edc18d832101f900b6005859f007600b4023800701d2023c06a873c808f00b4463803b0016167c0bf8079016e023c14a80d50eae011c443833d1075011e3ab833f108500b6016803b82e2030c097807900f900b6005859f005605fc0648127025a001c047800900f21b240cd81190abe068c152802d0275002605e8139017d001e00582948003129c003804900120002003c0070013008400480c30191001e010800b000e01e40294007800e0084038800102fe0fa40ba80bd017e02ac0cd80a5007611a423580f307be0d6c251807f0dd1001e0108071000205fc00580070ae6231c0d682a505360bbc05581f3035210242008295084d001e010800b000e011c352819b0179001e01080710002002c015817f02e2030c003807903520ce405f84090802096401984b1049a01fe13d85e7017e023401581110b590006000807e80e3002c4b882fd017204da000c4a700e20084015848d0002029c055819f069d01fe2538071004200ac248848d116e000405388e70336067c01d4077838e0934120813a80c3011403b4035812a19a2002c3bb0cc200141db80350862018203bc93b11a1018e44a853b088a01fa01cc1490b3d00a60678334803f097405e8075042a236c0128029065e007c249402986ee018c1d1401f80ea085446d80e30852002c14b82950452037a007c1fb0bb100061dd80bd0052003c05d8093010a05e401183ed07de0cb400083df06b6092c24940018776002c05e8029001e1b2405d809306460cb42cf82af0546000424983a7049e007a014c0bd00460fb41f7832307760cb405d8029033e027c0bb8493007212044db808903d201dc06283de80ef002c0688359019612c446f820b00ed031605e8323084a1a3203bc44d039a01dc41f402381e20fdc1db80c5016e0cb424c89b708e6104c24b80eb0016134418180d7053a008c0e9875f08660b9c23082930ace08bc0d240c580f2002c2cf80c501ea030c05d80a107ee0edc1d480eb01ca01942e180e703dd03d606283f700160a54075832901ca01ca062c0c507ee0edc17e80c8818b03ac00583f706520394062829700e503161fb80f500160cb418180d705260b9c24b80c5053903d61fb832d093103c607883f7065a0ca4402833d0e9903c605b83f7065a1db41fb8323065a0d1440940ef873a09aa075c3f701d603bc05b83450ee903be1948755067a203a03fc07f037103ae191881a80ff043c189405180a201fa073c1531305039613d84dd06061342070c20d135d030e1f480c280a7014c0d640d383de034a06fc21505da06f2059c0010e2602cc27e40dd8392219c10a829b01d5030613280c10529036e045833481b31e9c0a387e281ab03640d9807504ba03541f380210742026c19283cb079a0c5418f813d117e1f743f787f5020201cc05b82590ece24dc3e287ce81ab03540d940d983660ecc06ac5eb0f5205441c58325063e06c400a40d38b9e16f430782e505a900d601a80cf87761982057c09f11f6222201ac035017a020402c853f031e027c111889280c30eec05f812b027a000409a822504a2018415a818f0a46003c04f81dd003a099445684070631) (q (ReplayFast.packedGroup 6 0x9d4270808e8043005c00780b7003a0d0c00fc74b067a2002007c01d0436005c002801900060ddc007401d800a005c00c80030fd2208c00e8809067a1d4405b8771068a1f1440b83770fb1007600b80050032000c000800b06520c7c40f8817068a10e423287710aca0b1444a857b0f6900662468022802f001c00280bd017e005c02e872b06861ccc245802900a1004600882f309c2001c002802307ee02f405f8725002e016c067803d0e46014421f848b0e650046000800304f600441fb84dd001600642cf82370b860afc0f3401b8f6a0e2440f40198bae17942e082bf05c226aa00bc001017a0a1405f4011800e00140008011017a02fc04080cf016a014402e848b02e50046005829704f6008c03a84dd031e000c0008091077600742e18237021a064c2d64003800602ec05080010b861104270801105ca06542868583000a137423d885d046d0046001800507660edc220849100de038c03c84e100420f2c005847b04d20044465846703be042c1198072802300141db83b3088212440378079000602ec11880a101c6225c24680010b86138426e80210016167c1f3809b02c2004406e83a7002e0a54094803b004d005e12486790425004635181290076078a001c3b7000a0ecc220849100de038c44b848d09c20f9c04d80b70022085400f86a305da000c10f4011800a0edc1d98441092201bc05b80e3112e123426e800b0b3e0f9c04d847b114e07ec0f54007800a004400384910881001e008801700ca02f400280010016158c00380ad091612441fb82190122006407f89630bd601ec00a801b102e0e443da401b8022019405e8563002e002c00284910432001c056848b07ee024400c800101fe258c03d85eb007e02fc067802d003600941a182210fa5001e0088065017a158c0038065017a000405f8081016a0bb400280250022060c00b800b0922122c43383f7042602441378019052e00c40c7809e800f001403280bd0022000405f8081016a060c2b18017001600ac04880070916023c0db803386861fc2003c065017a000405f8081016a060c003402b80ca02f400080bf010202d4005897d0cc2167c0c180ed00650046012801700ca02fc05e8081000a0004005802b066a0cdc131805d0cc210a40b78011016a167c0c180ed10ea009c019c28d01d100ae012801700ca02fc05e8081000a00041db80cf00a20ccc05a887500560bb413c82ad061100ae03280bd017e00140678051076e0ccc43a81be804f0bb40e2402580ca02fc0028025004e0edc0678144804f02fc19a833704c60ddc214816e804b112c002841f01e6019405f80bd010200044d782090406038402d801709220fdc0488321003200c40088201030a07a404f401980ca048c1a182c2802f019405f80bd01020014000800b0a7e00241db8091019e04d400b80e104ce0ddc1998491023603943f883430ff1005e0328005001b02fc00480cf076e02f4040800107ba14fc006818b09160cca006c001001604d417682510426219c14f8967015d002605f83f700120ecc330815e80130fdc05e80bf010200041ee80590a7e002c09a82ed0262009405888670922036a002c005002e02f405f80090e5a003402080430f5e1f5429f8025026100360048005001a005c396881d0676200c01780bf017a0204000800b00321f0c218816f004e01641ee813502660bb40594027802e001402f8009000a005c396881d0676200c218800b0b3e21a40744009802e003400280a9001206bc013814701d21ecc01583350f5a247402280190f4500ae00480170152009c0a387b306761eac00281af017e02f4040800100ba0c7405a87b103ea1034015837711ce1e94219887b094100ae018800b07ce0ecc04d809f020224c42844027802e02fc0548005001206bc01880bd01020004005871b004e1c9c015805d016a00cc1f383b30136027c080823f0a1100ce02e80a48057005c054800500120fdc19a872b0686123c13e4009802e02a405f80bd000a0fdc29f800900b20b4c019814d005600bc01a83350e560d0c0c880b10e6500ae00b80a9000a002405f80bd0a7e0b4c019814d005500d600b80a9000a002401280bf017a14fc1698033029a1c8c005800101de0054221800d01020f740fa831d0e5e103422f85650ad214ec29481b5043a094c0eb81350e420ecc4984033802e02f405f808100020f74002802500b214fc006825d00161c643c1833b00861e2400c802f0f020044218816f002602ca00bc0170176023403a800507ee1374000800b00660c942cf85c3014a124c1f38485013600d411c85030a0a05040be85ac806b01d401980a5000a0f9c04d8325092612141d980010b860fdc270800b0b3e005c05d808d09ba00d401b82390a0a11542dc82bf0b3100de11c85030a0a14dc0a1817d014616da01ac033000a0c7c401833b103900ce01a8017017600141fb84e1068e0d1440b868b0d1a123c01b8033015100de005859f000a0fdc00085c309ba140c08685ea806b005c00283f709ba00043b585c306861bca019c32f00f2068412e800b07ce00841d9836106c606ec04d8931018e07b425f8076802f005c00280a107ee137400084930b8612143794017865600da006c7e7001a1f9400b832b010d005e00287e3017a02fc39280a901b2053429f8784801b00143f1800b08b6) (ReplayFast.packedGroup 4 0x8009000a208c00183431025000e0018009002d0016001802309220012001c0090002000c00380bd0e661cbc2b1809c801300040038005091600643974001800a116c004800b00320002005c0bf00520cca000c0110012003c0fa8003000a00040058079002a02dc118800d00260d0c3a581d50f82232c4af80b303a601b410481350fa6012c3d64013802a0034194825d00f2003c11880b7002200240fa8003000a000400588170ea207543e388cb12be02cc0368013026a08fc00d82730b390056004821b102e0d143b8400d801202dc00f834310120cf43a840098006002402b81668013000c1bb800f000e001410a834b002a0034017831b063e056c39680090e461c6c013825a801b000c1bb800f042a0d2c00a81590866001c00280170e461ca420884610aca14ec00680670e35005e007800306ee08541a5801501420004005802309ba060c2e1808b12c61a4c12a808f03ca095a008c00f0006001c392807500220c7c1bb85e10fbe085419e80b70e89004600387250046001424680550fd1003e00280170046124400b8011003a008418f8033002e00740108329063e002c0008003001e0b141a1881100721eb2010c017002201d401180030002002c00780b7058a01cc010837710ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14862 : (runProg 6 (evenMask 217) (s14862,get4 s14862 0) p14862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h40 h60 h80 h84 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4301 u20 20) u60 60) u84 84) u124 124)
  have u81 := (R (R (R (R Z4302 u20 20) u60 60) u84 84) u124 124)
  have u33 := (R (R (R (R Z4303 u20 20) u60 60) u84 84) u124 124)
  have u97 := (R (R (R (R Z4304 u20 20) u60 60) u84 84) u124 124)
  have u38 := (R (R (R (R (R Z5387 u20 20) u60 60) u84 84) u102 102) u124 124)
  have u62 := (R (R (R (R (R Z5415 u20 20) u60 60) u84 84) u124 124) u126 126)
  have u63 := (R (R (R (R (R Z5416 u20 20) u60 60) u84 84) u124 124) u127 127)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u36 := (R u40 (R u39 (R u38 Z2031 38) 39) 40)
  have u48 := (R u40 (R u39 (R u38 Z2032 38) 39) 40)
  have u56 := (R u40 (R u39 (R u38 Z2033 38) 39) 40)
  have u8 := (R u40 (R u39 (R u38 Z2034 38) 39) 40)
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u72 := (R (R (R (R (R Z4796 u8 8) u20 20) u60 60) u84 84) u124 124)
  have u100 := (R (R (R (R (R Z5379 u20 20) u36 36) u60 60) u84 84) u124 124)
  have u112 := (R (R (R (R (R Z5409 u20 20) u48 48) u60 60) u84 84) u124 124)
  have u120 := (R (R (R (R (R Z5412 u20 20) u56 56) u60 60) u84 84) u124 124)
  have good : Claims4 f s14862 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7444 u16 16) u80 80),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1172,(R u113 Z2507 113),(R (R Z5595 u60 60) u124 124)⟩,⟨(R u65 Z221 65),Z1419,(R u120 Z2773 120),(R (R Z6298 u16 16) u80 80)⟩,⟨Z508,(R (R Z1656 u80 80) u88 88),Z3413,Z6594⟩,⟨(R (R Z695 u16 16) u46 46),Z2186,Z3873,(R (R Z7188 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7472 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1227 u8 8) u20 20) u56 56),(R u113 Z2550 113),Z5992⟩,⟨Z300,(R u93 Z1487 93),(R u113 Z2921 113),(R Z6354 u88 88)⟩,⟨Z547,(R u100 Z1852 100),Z3531,(R (R Z6779 u16 16) u80 80)⟩,⟨(R Z773 u80 80),Z2237,(R (R Z4988 u60 60) u124 124),Z7287⟩⟩,⟨⟨⟨(R u1 Z90 1),Z7702,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1348,(R u49 Z2589 49),Z6080⟩,⟨Z406,(R u29 Z1506 29),(R (R Z3046 u124 124) u127 127),Z6428⟩,⟨Z568,(R (R u38 (R Z1949 u37 37) 38) u46 46),Z3635,Z6855⟩,⟨(R (R Z985 u81 81) u84 84),(R u112 (R u100 Z2286 100) 112),(R (R Z5202 u20 20) u84 84),(R (R Z7402 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z129 65),Z1388,(R (R (R Z2651 u20 20) u36 36) u56 56),Z6182⟩,⟨Z483,(R u29 Z1567 29),(R u120 (R u112 Z3310 112) 120),Z6500⟩,⟨Z606,Z2146,Z3763,(R (R Z7068 u16 16) u80 80)⟩,⟨Z1131,(R u112 (R u109 Z2356 109) 112),(R (R Z5357 u20 20) u84 84),(R (R (R Z7425 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7449 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1191,(R u113 Z2515 113),(R (R Z5660 u60 60) u124 124)⟩,⟨(R u65 Z233 65),Z1442,(R (R Z2839 u103 103) u127 127),(R (R Z6312 u16 16) u80 80)⟩,⟨Z512,(R u38 Z1729 38),Z3456,Z6656⟩,⟨(R Z718 u80 80),Z2198,Z3877,(R (R Z7192 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7480 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1287 93),(R u113 Z2554 113),Z6016⟩,⟨(R u72 Z329 72),(R u93 Z1491 93),Z2946,Z6368⟩,⟨Z554,(R u100 Z1859 100),Z3547,(R (R Z6783 u16 16) u80 80)⟩,⟨(R (R Z907 u17 17) u20 20),Z2242,(R (R Z5075 u20 20) u84 84),(R (R Z7296 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7788,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1355,(R u113 Z2604 113),Z6096⟩,⟨(R u65 Z440 65),(R u62 (R u29 Z1510 29) 62),(R (R Z3050 u124 124) u127 127),Z6438⟩,⟨Z575,(R u39 Z1996 39),Z3675,(R (R Z6936 u16 16) u80 80)⟩,⟨(R u93 Z1070 93),(R u109 Z2315 109),(R (R Z5255 u60 60) u124 124),(R (R Z7408 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1395,(R u120 (R u100 Z2660 100) 120),Z6198⟩,⟨Z491,(R u93 Z1581 93),Z3328,Z6534⟩,⟨(R Z616 u80 80),(R Z2159 u46 46),Z3795,(R (R Z7072 u16 16) u80 80)⟩,⟨Z1141,(R u112 (R u109 Z2412 109) 112),(R (R (R (R Z5400 u20 20) u60 60) u84 84) u124 124),(R (R (R Z7430 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z7454 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R Z1195 u88 88),(R u49 Z2525 49),(R (R Z5840 u60 60) u124 124)⟩,⟨(R u72 Z275 72),(R Z1462 u124 124),(R u120 Z2877 120),(R (R Z6328 u16 16) u80 80)⟩,⟨Z531,Z1765,Z3465,Z6680⟩,⟨(R (R Z746 u16 16) u47 47),Z2209,Z3882,(R (R Z7198 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7488 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1321,(R u113 Z2558 113),Z6036⟩,⟨Z340,(R u93 Z1496 93),(R (R Z2993 u124 124) u126 126),Z6408⟩,⟨Z559,(R (R u100 Z1866 100) u104 104),Z3591,(R (R Z6788 u16 16) u80 80)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R (R Z2268 u36 36) u48 48) u60 60),(R (R Z5112 u60 60) u124 124),(R (R Z7301 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z115 65),Z1359,(R u113 Z2614 113),Z6144⟩,⟨(R u65 Z452 65),(R u93 Z1531 93),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R Z6456 u88 88)⟩,⟨Z585,(R u109 Z2110 109),Z3729,(R (R Z6942 u16 16) u80 80)⟩,⟨(R Z1091 u81 81),(R u109 Z2319 109),(R (R (R (R Z5324 u20 20) u60 60) u84 84) u124 124),(R (R Z7413 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z1408,(R u113 Z2713 113),Z6218⟩,⟨Z498,(R u93 Z1593 93),Z3339,Z6552⟩,⟨(R u45 (R u29 Z637 29) 45),Z2177,Z3806,(R (R Z7078 u16 16) u80 80)⟩,⟨(R Z1145 u88 88),(R u112 (R Z2482 u104 104) 112),(R (R Z5461 u60 60) u124 124),(R (R Z7435 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7459 u16 16) u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1199 u88 88),(R u49 Z2530 49),(R (R Z5970 u16 16) u80 80)⟩,⟨(R u72 Z285 72),(R (R u29 Z1483 29) u61 61),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z6341 u16 16) u80 80)⟩,⟨Z543,(R (R Z1817 u97 97) u103 103),Z3496,(R (R Z6749 u16 16) u80 80)⟩,⟨Z767,Z2225,Z3886,Z7254⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7659 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1335,(R u49 Z2578 49),Z6060⟩,⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R u29 Z1501 29),(R (R Z2998 u124 124) u126 126),Z6416⟩,⟨Z563,(R (R (R Z1920 u97 97) u102 102) u103 103),Z3615,(R (R Z6792 u16 16) u80 80)⟩,⟨(R (R Z960 u17 17) u20 20),(R u112 Z2275 112),(R (R Z5145 u60 60) u124 124),Z7323⟩⟩,⟨⟨(R u65 Z125 65),Z1369,Z2626,Z6164⟩,⟨Z472,(R u29 Z1556 29),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R Z6476 u88 88)⟩,⟨Z595,(R u109 Z2128 109),Z3738,Z6989⟩,⟨Z1111,(R u109 Z2324 109),(R (R (R (R Z5337 u20 20) u60 60) u84 84) u124 124),(R (R Z7419 u16 16) u80 80)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z1412,Z2731,Z6254⟩,⟨Z502,(R Z1629 u16 16),Z3355,Z6584⟩,⟨(R u109 (R u93 Z664 93) 109),Z2182,Z3854,Z7124⟩,⟨Z1154,(R u112 (R (R Z2487 u80 80) u104 104) 112),(R (R Z5529 u60 60) u124 124),(R (R Z7440 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z7446 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1186,(R u113 Z2508 113),(R (R Z5605 u60 60) u124 124)⟩,⟨(R u65 Z226 65),Z1425,(R (R Z2785 u102 102) u126 126),(R (R Z6300 u16 16) u80 80)⟩,⟨Z509,(R (R Z1657 u80 80) u88 88),Z3434,Z6596⟩,⟨(R Z696 u46 46),Z2188,Z3874,(R (R Z7189 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7475 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1255 29),(R u113 Z2551 113),Z5996⟩,⟨(R u39 Z316 39),(R u93 Z1488 93),(R u113 Z2927 113),Z6358⟩,⟨Z548,(R u100 Z1853 100),Z3540,(R (R Z6780 u16 16) u80 80)⟩,⟨(R Z774 u80 80),Z2238,(R (R Z4999 u60 60) u124 124),(R (R Z7293 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7713,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1349,(R u49 Z2590 49),Z6084⟩,⟨(R u1 Z408 1),(R u62 (R u29 Z1507 29) 62),(R (R Z3047 u124 124) u127 127),Z6432⟩,⟨Z569,(R u40 (R u39 Z1983 39) 40),Z3641,Z6880⟩,⟨(R (R Z986 u81 81) u84 84),(R (R (R (R u45 (R Z2312 u37 37) 45) u46 46) u47 47) u61 61),(R (R (R (R Z5205 u20 20) u60 60) u84 84) u124 124),(R (R Z7404 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z130 65),Z1391,(R (R (R Z2652 u20 20) u36 36) u60 60),Z6184⟩,⟨Z486,(R u63 (R u29 Z1568 29) 63),Z3319,Z6516⟩,⟨Z607,Z2150,Z3767,(R (R Z7069 u16 16) u80 80)⟩,⟨Z1138,(R u112 (R u109 Z2359 109) 112),(R (R (R (R Z5360 u20 20) u60 60) u84 84) u124 124),(R (R (R Z7427 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7450 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5690 u60 60) u124 124)⟩,⟨Z244,Z1445,(R u120 Z2867 120),(R (R Z6314 u16 16) u80 80)⟩,⟨Z518,(R (R Z1736 u33 33) u36 36),Z3460,Z6660⟩,⟨(R Z719 u80 80),Z2199,Z3878,(R (R Z7193 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7481 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1292 93),(R u113 Z2555 113),Z6020⟩,⟨(R u72 Z331 72),(R u93 Z1492 93),(R u62 Z2965 62),Z6386⟩,⟨Z555,(R u100 Z1860 100),Z3566,(R (R Z6784 u16 16) u80 80)⟩,⟨Z926,Z2246,(R (R Z5081 u20 20) u84 84),(R (R Z7297 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7793,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1356,(R u113 Z2605 113),Z6114⟩,⟨(R u65 Z441 65),(R u93 Z1527 93),(R u109 (R u93 Z3150 93) 109),Z6440⟩,⟨Z579,(R (R u39 (R Z2003 u37 37) 39) u47 47),Z3684,(R (R Z6937 u16 16) u80 80)⟩,⟨(R u93 Z1077 93),(R u109 Z2316 109),(R (R Z5265 u60 60) u124 124),(R (R Z7409 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z1396,(R u120 (R u100 Z2666 100) 120),Z6200⟩,⟨Z492,(R u93 Z1582 93),Z3333,Z6536⟩,⟨(R Z617 u80 80),Z2170,Z3797,(R (R Z7073 u16 16) u80 80)⟩,⟨(R Z1142 u88 88),(R u109 Z2421 109),(R (R (R (R Z5405 u20 20) u60 60) u84 84) u124 124),(R (R (R Z7431 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z7455 u16 16) u80 80),Z35,Z35⟩,(R Z1196 u88 88),(R u49 Z2526 49),Z5874⟩,⟨(R u72 Z276 72),(R (R Z1463 u84 84) u124 124),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z6330 u16 16) u80 80)⟩,⟨Z539,(R (R Z1789 u33 33) u36 36),Z3467,Z6690⟩,⟨(R (R Z747 u16 16) u47 47),(R Z2212 u47 47),Z3883,(R (R Z7199 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7519,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1322,Z2575,Z6040⟩,⟨Z343,(R u93 Z1497 93),(R (R Z2994 u124 124) u126 126),Z6410⟩,⟨Z560,(R (R u100 Z1867 100) u104 104),Z3595,(R (R Z6789 u16 16) u80 80)⟩,⟨(R Z934 u81 81),(R u112 Z2269 112),(R (R Z5124 u60 60) u124 124),(R (R Z7302 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z116 65),Z1360,(R u113 Z2615 113),Z6148⟩,⟨Z455,(R u93 Z1532 93),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6460 u88 88)⟩,⟨(R Z590 u16 16),(R u109 Z2115 109),Z3733,(R (R Z6944 u16 16) u80 80)⟩,⟨Z1095,(R u109 Z2320 109),(R (R Z5328 u20 20) u84 84),(R (R Z7414 u16 16) u80 80)⟩⟩,⟨⟨(R u72 Z172 72),Z1409,(R u113 Z2714 113),Z6238⟩,⟨Z499,Z1606,Z3351,Z6554⟩,⟨(R u109 (R u93 Z654 93) 109),Z2178,Z3823,(R (R Z7080 u16 16) u80 80)⟩,⟨(R Z1147 u88 88),(R u112 (R (R Z2483 u80 80) u104 104) 112),(R (R Z5491 u60 60) u124 124),(R (R Z7437 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7460 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1203,(R u49 Z2531 49),Z5980⟩,⟨(R u72 Z287 72),(R u93 Z1484 93),(R u49 Z2895 49),(R (R Z6342 u16 16) u80 80)⟩,⟨Z544,(R u100 Z1846 100),Z3498,(R (R Z6764 u16 16) u80 80)⟩,⟨Z768,Z2233,(R (R Z4939 u20 20) u84 84),Z7262⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7690,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1344,(R u49 Z2579 49),Z6068⟩,⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R u29 Z1502 29),Z2999,Z6422⟩,⟨Z564,(R u40 (R u38 Z1936 38) 40),Z3619,Z6809⟩,⟨Z979,(R u112 (R u100 Z2279 100) 112),(R (R Z5175 u60 60) u124 124),(R (R Z7398 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z126 65),Z1380,Z2628,Z6170⟩,⟨Z475,(R u63 (R u29 Z1557 29) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z6488 u88 88)⟩,⟨Z599,(R Z2133 u97 97),Z3739,Z7028⟩,⟨Z1119,(R u109 Z2325 109),(R (R Z5340 u20 20) u84 84),(R (R Z7421 u16 16) u80 80)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z1413,Z2734,Z6258⟩,⟨Z503,(R Z1630 u16 16),Z3357,Z6588⟩,⟨Z671,Z2183,Z3861,Z7125⟩,⟨Z1155,(R u49 Z2490 49),(R (R Z5539 u60 60) u124 124),(R (R Z7441 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7447 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1187,(R u113 Z2511 113),(R (R Z5635 u60 60) u124 124)⟩,⟨(R u65 Z227 65),(R (R Z1437 u20 20) u60 60),Z2787,(R (R (R Z6302 u16 16) u80 80) u88 88)⟩,⟨Z510,(R (R Z1658 u80 80) u88 88),Z3451,Z6636⟩,⟨Z714,Z2189,Z3875,(R (R (R Z7190 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7477 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1281 93),(R u113 Z2552 113),Z6008⟩,⟨(R u39 Z320 39),(R u93 Z1489 93),(R u113 Z2933 113),Z6362⟩,⟨Z550,(R u100 Z1854 100),Z3545,(R (R (R Z6781 u16 16) u80 80) u88 88)⟩,⟨(R (R Z905 u17 17) u20 20),Z2239,(R (R Z5009 u60 60) u124 124),(R (R Z7294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7720,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1353,(R u49 Z2591 49),Z6088⟩,⟨Z429,(R u29 Z1508 29),(R (R Z3048 u124 124) u127 127),Z6434⟩,⟨Z573,(R u40 (R u39 Z1984 39) 40),Z3642,(R (R (R Z6934 u16 16) u80 80) u88 88)⟩,⟨(R Z988 u81 81),(R u109 Z2313 109),(R (R Z5219 u60 60) u124 124),(R (R Z7405 u16 16) u80 80)⟩⟩,⟨⟨Z141,Z1392,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6190⟩,⟨Z488,(R u63 (R u29 Z1569 29) 63),Z3320,Z6518⟩,⟨(R Z613 u80 80),Z2151,Z3793,(R (R (R Z7070 u16 16) u80 80) u88 88)⟩,⟨Z1139,(R u109 Z2362 109),(R (R Z5367 u20 20) u84 84),(R (R (R Z7428 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7451 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,(R u49 Z2523 49),(R (R Z5735 u60 60) u124 124)⟩,⟨Z247,(R Z1460 u84 84),(R u120 Z2868 120),(R (R Z6316 u16 16) u80 80)⟩,⟨Z519,(R u100 Z1753 100),Z3462,Z6668⟩,⟨(R Z720 u80 80),Z2204,Z3880,(R (R Z7195 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7484 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1293 93),(R u113 Z2556 113),Z6024⟩,⟨(R u72 Z332 72),(R u93 Z1493 93),(R Z2970 u60 60),Z6390⟩,⟨Z556,(R u100 Z1864 100),Z3575,(R (R Z6786 u16 16) u80 80)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z2264 u36 36) u48 48),(R (R (R (R Z5085 u20 20) u60 60) u84 84) u124 124),(R (R Z7298 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z103 1),Z1357,(R u113 Z2612 113),Z6120⟩,⟨(R u65 Z446 65),(R u93 Z1528 93),(R u109 (R u93 Z3151 93) 109),Z6442⟩,⟨Z580,(R u45 Z2084 45),Z3710,(R (R Z6940 u16 16) u80 80)⟩,⟨(R u93 Z1082 93),(R u109 Z2317 109),(R (R Z5295 u60 60) u124 124),(R (R (R Z7411 u16 16) u80 80) u88 88)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1406,(R (R Z2705 u37 37) u61 61),Z6206⟩,⟨Z495,(R u93 Z1590 93),Z3335,Z6542⟩,⟨(R u45 (R u29 Z628 29) 45),Z2171,Z3799,(R (R Z7076 u16 16) u80 80)⟩,⟨(R Z1143 u88 88),(R u112 Z2467 112),(R (R Z5440 u60 60) u124 124),(R (R (R Z7432 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7456 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1197 u88 88),(R u49 Z2528 49),Z5956⟩,⟨Z281,(R (R Z1464 u84 84) u124 124),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z6332 u16 16) u80 80)⟩,⟨Z541,(R u100 Z1799 100),Z3489,Z6694⟩,⟨(R (R Z748 u16 16) u47 47),Z2223,Z3884,(R (R Z7200 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7604,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1323,(R u49 Z2576 49),Z6052⟩,⟨(R Z352 u103 103),(R u93 Z1498 93),(R (R Z2995 u124 124) u126 126),Z6412⟩,⟨Z561,(R (R u100 Z1869 100) u104 104),Z3613,(R (R Z6790 u16 16) u80 80)⟩,⟨(R (R Z958 u17 17) u20 20),(R u100 Z2270 100),(R (R Z5135 u60 60) u124 124),(R (R Z7303 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z117 65),Z1362,(R u113 Z2616 113),Z6152⟩,⟨Z459,(R u93 Z1534 93),(R u63 (R (R Z3232 u47 47) u61 61) 63),(R Z6468 u88 88)⟩,⟨Z593,(R u109 Z2116 109),Z3735,(R (R Z6945 u16 16) u80 80)⟩,⟨Z1107,(R u109 Z2321 109),(R (R Z5329 u20 20) u84 84),(R (R Z7416 u16 16) u80 80)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z1410,(R u113 Z2719 113),Z6242⟩,⟨Z500,Z1624,Z3352,Z6556⟩,⟨(R u109 (R u93 Z660 93) 109),Z2179,Z3830,(R (R Z7081 u16 16) u80 80)⟩,⟨Z1148,(R u112 (R (R Z2485 u80 80) u104 104) 112),(R (R Z5496 u60 60) u124 124),(R (R Z7438 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7469 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1224 u8 8) u20 20) u56 56),(R u49 Z2532 49),(R Z5984 u88 88)⟩,⟨Z290,(R u93 Z1485 93),(R u49 Z2901 49),(R (R Z6344 u16 16) u80 80)⟩,⟨Z545,(R u100 Z1847 100),Z3500,Z6766⟩,⟨(R Z771 u80 80),Z2235,(R (R Z4946 u20 20) u84 84),Z7284⟩⟩,⟨⟨⟨Z88,Z7694,Z88,Z88⟩,Z1346,(R u49 Z2587 49),Z6074⟩,⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R u29 Z1503 29),(R u63 Z3018 63),Z6424⟩,⟨Z565,(R u40 (R u38 Z1937 38) 40),Z3620,Z6832⟩,⟨Z980,(R u112 Z2281 112),(R (R Z5180 u60 60) u124 124),(R (R (R Z7399 u16 16) u80 80) u88 88)⟩⟩,⟨⟨(R u65 Z127 65),Z1382,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z6176 u16 16) u80 80)⟩,⟨Z478,(R u29 Z1565 29),Z3264,Z6494⟩,⟨Z601,Z2136,Z3741,Z7050⟩,⟨Z1127,(R u109 Z2326 109),(R (R Z5345 u20 20) u84 84),(R (R (R Z7423 u16 16) u80 80) u88 88)⟩⟩,⟨⟨Z194,Z1414,(R u62 (R u38 Z2754 38) 62),Z6260⟩,⟨Z504,(R (R Z1653 u80 80) u88 88),Z3359,Z6590⟩,⟨(R (R Z693 u16 16) u46 46),Z2184,Z3866,Z7164⟩,⟨Z1158,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5569 u60 60) u124 124),(R (R Z7442 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7448 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1190,(R u113 Z2512 113),(R (R Z5640 u60 60) u124 124)⟩,⟨(R u65 Z232 65),Z1440,(R u63 (R u39 Z2807 39) 63),(R (R Z6310 u16 16) u80 80)⟩,⟨Z511,Z1712,Z3452,Z6638⟩,⟨Z715,Z2197,Z3876,(R (R Z7191 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7479 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1286 93),(R u113 Z2553 113),Z6012⟩,⟨(R u72 Z328 72),(R u93 Z1490 93),Z2942,Z6366⟩,⟨Z551,(R u100 Z1858 100),Z3546,(R (R Z6782 u16 16) u80 80)⟩,⟨(R (R Z906 u17 17) u20 20),Z2240,(R (R Z5070 u60 60) u124 124),(R (R (R Z7295 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7760,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1354,(R u113 Z2602 113),Z6092⟩,⟨(R u65 Z434 65),(R u62 (R u29 Z1509 29) 62),(R Z3049 u124 124),Z6436⟩,⟨Z574,(R u40 (R u39 Z1987 39) 40),Z3649,(R (R Z6935 u16 16) u80 80)⟩,⟨(R u29 Z1044 29),(R u109 Z2314 109),(R (R Z5244 u60 60) u124 124),(R (R Z7407 u16 16) u80 80)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z1394,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6194⟩,⟨Z489,(R u93 Z1580 93),Z3323,Z6520⟩,⟨(R Z614 u80 80),Z2156,Z3794,(R (R Z7071 u16 16) u80 80)⟩,⟨Z1140,(R u112 (R u109 Z2409 109) 112),(R (R (R (R Z5370 u20 20) u60 60) u84 84) u124 124),(R (R (R Z7429 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7452 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1194,(R u49 Z2524 49),(R (R Z5740 u60 60) u124 124)⟩,⟨(R u38 Z267 38),(R (R Z1461 u84 84) u124 124),(R u120 Z2871 120),(R (R Z6326 u16 16) u80 80)⟩,⟨Z522,(R (R Z1763 u97 97) u102 102),Z3463,Z6676⟩,⟨(R Z721 u80 80),Z2205,Z3881,(R (R Z7197 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7486 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1307,(R u113 Z2557 113),Z6032⟩,⟨(R u72 Z334 72),(R u93 Z1495 93),Z2982,(R Z6404 u88 88)⟩,⟨Z557,(R (R u100 Z1865 100) u104 104),Z3585,(R (R Z6787 u16 16) u80 80)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R Z2267 u36 36) u48 48) u60 60),(R (R Z5099 u60 60) u124 124),(R (R Z7300 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z104 1),Z1358,(R u113 Z2613 113),Z6136⟩,⟨(R u65 Z447 65),(R u93 Z1529 93),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R Z6452 u88 88)⟩,⟨Z581,(R u45 Z2090 45),Z3719,(R (R Z6941 u16 16) u80 80)⟩,⟨(R u93 Z1083 93),(R u109 Z2318 109),(R (R Z5300 u60 60) u124 124),(R (R Z7412 u16 16) u80 80)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z1407,(R u113 Z2708 113),Z6216⟩,⟨Z497,(R u93 Z1591 93),Z3337,Z6548⟩,⟨(R u45 (R u29 Z634 29) 45),Z2176,Z3800,(R (R Z7077 u16 16) u80 80)⟩,⟨(R Z1144 u88 88),(R u112 Z2473 112),(R (R Z5451 u60 60) u124 124),(R (R Z7434 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7457 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1198 u88 88),(R u49 Z2529 49),Z5964⟩,⟨(R u72 Z284 72),(R (R Z1465 u84 84) u124 124),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z6334 u16 16) u80 80)⟩,⟨Z542,(R u100 Z1800 100),Z3495,Z6696⟩,⟨(R Z750 u47 47),Z2224,Z3885,(R (R Z7201 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7629,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1330,(R u49 Z2577 49),(R Z6056 u88 88)⟩,⟨(R u72 Z380 72),(R u93 Z1499 93),(R Z2996 u124 124),Z6414⟩,⟨Z562,(R (R u100 Z1870 100) u104 104),Z3614,(R (R Z6791 u16 16) u80 80)⟩,⟨(R (R Z959 u17 17) u20 20),(R u112 (R u100 Z2273 100) 112),Z5141,(R (R Z7305 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z118 65),Z1368,(R u113 Z2617 113),Z6156⟩,⟨Z471,(R u29 Z1555 29),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R Z6472 u88 88)⟩,⟨Z594,(R u109 Z2122 109),Z3737,Z6985⟩,⟨Z1108,(R u109 Z2323 109),(R (R Z5334 u20 20) u84 84),(R (R Z7418 u16 16) u80 80)⟩⟩,⟨⟨(R u72 Z178 72),Z1411,(R u113 Z2720 113),Z6244⟩,⟨Z501,Z1628,Z3353,Z6580⟩,⟨(R u109 (R u93 Z663 93) 109),Z2180,Z3843,Z7119⟩,⟨Z1149,(R u112 (R (R Z2486 u80 80) u104 104) 112),(R (R Z5518 u60 60) u124 124),(R (R Z7439 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7470 u16 16) u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1226 u8 8) u20 20) u56 56),(R u113 Z2549 113),Z5988⟩,⟨(R Z298 u102 102),(R u93 Z1486 93),(R u49 Z2902 49),Z6350⟩,⟨Z546,(R u100 Z1848 100),Z3505,Z6770⟩,⟨(R Z772 u80 80),Z2236,(R (R (R (R Z4949 u20 20) u60 60) u84 84) u124 124),Z7286⟩⟩,⟨⟨⟨(R u1 Z89 1),Z7701,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1347,(R u49 Z2588 49),Z6076⟩,⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R u62 (R u29 Z1504 29) 62),Z3041,Z6426⟩,⟨Z567,(R u40 (R u38 Z1940 38) 40),Z3633,Z6845⟩,⟨(R (R Z983 u81 81) u84 84),(R u100 Z2283 100),(R (R Z5197 u20 20) u84 84),(R (R Z7401 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z128 65),Z1383,(R (R (R Z2650 u20 20) u56 56) u60 60),Z6178⟩,⟨Z481,(R u63 (R u29 Z1566 29) 63),(R u63 (R u62 Z3268 62) 63),Z6498⟩,⟨Z605,Z2144,Z3756,Z7067⟩,⟨Z1128,(R u109 Z2328 109),(R (R (R (R Z5349 u20 20) u60 60) u84 84) u124 124),(R (R (R Z7424 u16 16) u80 80) u88 88)⟩⟩,⟨⟨(R u1 Z195 1),Z1416,(R u120 Z2764 120),Z6276⟩,⟨Z507,(R Z1654 u88 88),Z3410,Z6592⟩,⟨(R (R Z694 u16 16) u46 46),Z2185,Z3868,(R (R Z7173 u16 16) u80 80)⟩,⟨Z1167,(R u113 Z2506 113),(R (R Z5574 u60 60) u124 124),(R (R Z7443 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14862 ok14862)
