import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s18976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033810990) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 1130533262130511942) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1062939679261392932) (lf 57729796874309) (lf 57729796874309)) (lf 3244303)) (node (node (lf 40133315338247) (lf 10403020812) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403519221927) (lf 882780300735184904) (lf 131403519221927) (lf 131403519221927)) (lf 48934106505241) (lf 3260777)) (node (node (lf 783713206245908614) (lf 140754333892628) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135801968320663) (lf 6125057704176870785044) (lf 135801968320663) (lf 135801968320663)) (lf 7449927751) (lf 12080930868)) (node (node (lf 100615985488019) (lf 91269867700262) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341871) (lf 12348751928) (lf 8523341871) (lf 8523341871)) (lf 69826975260727) (lf 15033630744))) (node (node (node (lf 1335435) (lf 14228652096) (lf 1335435) (lf 1335435)) (node (lf 12416508041) (lf 16845176920) (lf 12416508041) (lf 12416508041)) (node (lf 114362699792520) (lf 1153029268558086192) (lf 114362699792520) (lf 114362699792520)) (lf 3211559)) (node (node (lf 110511187435657) (lf 1071941932861472780) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 107761535320076) (lf 11879702701) (lf 11879702701)) (lf 14967038111) (lf 3375485)) (node (node (lf 10035389090457605734408) (lf 1130533258909286422) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106115288719513) (lf 6789140491931134230550) (lf 106115288719513) (lf 106115288719513)) (lf 197919140249672) (lf 1835171)) (node (node (lf 48932092846103) (lf 1130512369932877872) (lf 48932092846103) (lf 48932092846103)) (node (lf 1441187619047702576) (lf 13959495760) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 17249001717) (lf 6420241643651337650206))) (node (node (node (lf 11074084997) (lf 15034138710) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 1130537662861443182) (lf 11745452171) (lf 11745452171)) (node (lf 22549241872) (lf 108858631192646) (lf 22549241872) (lf 22549241872)) (lf 3277113)) (node (node (lf 112710479093899) (lf 1130511268139532302) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170899) (lf 81373390077966) (lf 12148170899) (lf 12148170899)) (lf 1876131) (lf 10939924496)) (node (node (lf 14161207443) (lf 13959913552) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 108862657576996) (lf 2056381) (lf 2056381)) (lf 17114718443) (lf 1008893187613507600)) (node (node (lf 1269907) (lf 1130512370469748792) (lf 1269907) (lf 1269907)) (node (lf 11953940559313576148996) (lf 747687704002871332) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 210015244632126) (lf 14228373534))) (node (node (node (lf 2617434119) (lf 1130511267736879112) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 107761266884616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 117112082825364) (lf 3211591)) (node (node (lf 25840603766799) (lf 1130494775867523092) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322458773) (lf 17181032462) (lf 134702322458773) (lf 134702322458773)) (lf 7852564549) (lf 864780749256523806)) (node (node (lf 7822230218758660702340) (lf 891802896575283236) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499765) (lf 130853024677926) (lf 499765) (lf 499765)) (lf 130857723101360) (lf 123158993698832)) (node (node (lf 303139) (lf 1062957274601717828) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 9002839860469435924516) (lf 963880284776317062) (lf 963880284776317062)) (lf 17248821441) (lf 109962706092076)))) (node (node (node (node (lf 548871) (lf 105565196386356) (lf 548871) (lf 548871)) (node (lf 12282355879) (lf 1107994370387132486) (lf 12282355879) (lf 12282355879)) (node (lf 57729259970569) (lf 140748495061028) (lf 57729259970569) (lf 57729259970569)) (lf 3424537)) (node (node (lf 9740205143286557491204) (lf 1130494775330652172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7010555477762724118670) (lf 936823495189987336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 2056415) (lf 3244397)) (node (node (lf 26939175854093) (lf 1130494776001740822) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076626847213796245654) (lf 9076536755975767752724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6912794663) (lf 12886237248)) (node (node (lf 118209782210711) (lf 1062940781927301158) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 114362363281476) (lf 12953575583) (lf 12953575583)) (lf 13798700558169410289718) (lf 1144037460855996440))) (node (node (node (lf 872488965) (lf 13691846728) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 138005084799064) (lf 12416589961) (lf 12416589961)) (node (lf 1053954476615417994) (lf 96764003287088) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3326247)) (node (node (lf 1138699) (lf 1107970729880502284) (lf 1138699) (lf 1138699)) (node (lf 1450159) (lf 9396092940) (lf 1450159) (lf 1450159)) (lf 15101313232) (lf 3383707)) (node (node (lf 114908697043081) (lf 140754333909014) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 738672809240461334) (lf 12416639129) (lf 12416639129)) (lf 7315742765) (lf 139653010448510)) (node (node (lf 48932092846089) (lf 96767425970224) (lf 48932092846089) (lf 48932092846089)) (node (lf 1153027620231151792) (lf 852056) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 17181884660) (lf 7084333437505344225310))) (node (node (node (lf 13221601413) (lf 1130481580922486792) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 78074452492296) (lf 26941055082509) (lf 26941055082509)) (lf 15101206729) (lf 3350935)) (node (node (lf 95118293082253) (lf 85221681332238) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308920467) (lf 675618015336906766) (lf 16308920467) (lf 16308920467)) (lf 1990891) (lf 89620667891736)) (node (node (lf 117108257235091) (lf 2056296) (lf 117108257235091) (lf 117108257235091)) (node (lf 2056383) (lf 129753378816036) (lf 2056383) (lf 2056383)) (lf 17114718383) (lf 7379481334988652527632)) (node (node (lf 103364630364308) (lf 1071957876786708536) (lf 103364630364308) (lf 103364630364308)) (node (lf 125908377247941) (lf 1153012775078117412) (lf 125908377247941) (lf 125908377247941)) (lf 9445881521099734106334) (lf 123159530684446))) (node (node (node (lf 10134560903) (lf 85221278679048) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 9127657480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48934106488855) (lf 3342663)) (node (node (lf 9961448981879765196806) (lf 1130511268542185492) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9002839869819446395028) (lf 7305649321597894688782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906676933) (lf 810742501865848876)) (node (node (lf 47832447000599) (lf 1062939682415673380) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 101166881374256) (lf 12685058221) (lf 12685058221)) (lf 16577896691) (lf 1144037460319125520)) (node (node (lf 1400995) (lf 1130537660042870852) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 882795692824231972) (lf 1646665) (lf 1646665)) (lf 3219847) (lf 1144037462198173740)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 138002668650576) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 1153018272770555942) (lf 57730333745161) (lf 57730333745161)) (lf 3473695)) (node (node (lf 10268778631) (lf 1130511268005314572) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959783715618958) (lf 81373255860236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1728667) (lf 3482023)) (node (node (lf 44533509398543) (lf 882790749182656534) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737953558581) (lf 96767089967126) (lf 35737953558581) (lf 35737953558581)) (lf 16577781959) (lf 13423370312)) (node (node (lf 7896026202252887867526) (lf 1098969578946330662) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325175) (lf 17181474884) (lf 17114325175) (lf 17114325175)) (lf 17114783975) (lf 123157383184436))) (node (node (node (lf 1409392645) (lf 15034024008) (lf 1409392645) (lf 1409392645)) (node (lf 101166211170440) (lf 138004682096744) (lf 101166211170440) (lf 101166211170440)) (node (lf 130305886822541) (lf 936849884542795832) (lf 130305886822541) (lf 130305886822541)) (lf 3244337)) (node (node (lf 13624270987) (lf 698140415144149006) (lf 13624270987) (lf 13624270987)) (node (lf 1450157) (lf 7231862344203410636812) (lf 1450157) (lf 1450157)) (lf 843877) (lf 684626310546522128)) (node (node (lf 7674638247921714299016) (lf 16845684774) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953526425) (lf 882787996242837526) (lf 12953526425) (lf 12953526425)) (lf 15906726061) (lf 954846693550129168)) (node (node (lf 101715094462613) (lf 1071953478740197424) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 16375513192) (lf 581699) (lf 581699)) (lf 17181868216) (lf 1008905283181117470))) (node (node (node (lf 1105927) (lf 10402988040) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 639585920856735752) (lf 59926403915789) (lf 59926403915789)) (lf 14430150867) (lf 3473729)) (node (node (lf 112711552966797) (lf 1062934733740933134) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987412517) (lf 101164599672846) (lf 64324987412517) (lf 64324987412517)) (lf 1876069) (lf 98966986522676)) (node (node (lf 99516339658901) (lf 16375832692) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056363) (lf 96768163708966) (lf 2056363) (lf 2056363)) (lf 16040960209) (lf 98965710602256)) (node (node (lf 1288063580368977934) (lf 891820488761327684) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8412634141899923931268) (lf 792723701350400036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9408965512754617893054) (lf 95669054717996))) (node (node (node (lf 11208351879) (lf 1130533257969762312) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 7305658325498614562824) (lf 26941189316623) (lf 26941189316623)) (lf 118211661586583) (lf 3318163)) (node (node (lf 96216999387271) (lf 1130517865612050452) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 1153011674090078222) (lf 65424767508519) (lf 65424767508519)) (lf 15369543845) (lf 11544059948)) (node (node (lf 87421443301523) (lf 1130500274633703462) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592311) (lf 11812012080) (lf 4362592311) (lf 4362592311)) (lf 16443662549) (lf 1008901984243531800)) (node (node (lf 10773348927598900822020) (lf 140754334285892) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 1153029267752779812) (lf 40136939708425) (lf 40136939708425)) (lf 3547567) (lf 7379517380278345973806)))) (node (node (node (node (lf 1204359) (lf 15033876534) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1130534362313244752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 1153022671488221232) (lf 114912455598217) (lf 114912455598217)) (lf 3227941)) (node (node (lf 110510650499205) (lf 85221547114508) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189365777) (lf 90169349013516) (lf 26941189365777) (lf 26941189365777)) (lf 15101321431) (lf 3342711)) (node (node (lf 44533509398537) (lf 85222218203158) (lf 44533509398537) (lf 44533509398537)) (node (lf 1405154423445291032) (lf 10067050518) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 197919140266084) (lf 1671363)) (node (node (lf 13745439023113) (lf 1130504673351368752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 129755660517446) (lf 1581121) (lf 1581121)) (lf 16577781943) (lf 1671324))) (node (node (node (lf 4630683653) (lf 15034122444) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 138005219033192) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027648652) (lf 936856481612562500) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3408183)) (node (node (lf 9887652990688889487364) (lf 747682759824424974) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450129) (lf 8707601870102859120652) (lf 1450129) (lf 1450129)) (lf 1892581) (lf 734173610343907344)) (node (node (lf 1204243) (lf 13154607172) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 91270471270436) (lf 1564861) (lf 1564861)) (lf 1067481769849749676) (lf 6420178585559972954128)) (node (node (lf 101165338640520) (lf 1130538758212337712) (lf 101165338640520) (lf 101165338640520)) (node (lf 1728707) (lf 17181818990) (lf 1728707) (lf 1728707)) (lf 208914994790460) (lf 918844285750149150))) (node (node (node (lf 4764803079) (lf 1130494775062216712) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 90169080578056) (lf 130304007577765) (lf 130304007577765)) (lf 134704470319301) (lf 3227973)) (node (node (lf 7527046286980976582794) (lf 1107970730014720014) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593337380) (lf 9530310670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7047258149) (lf 1335452)) (node (node (lf 117108525670533) (lf 747687708499165220) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 114360350015526) (lf 4362575925) (lf 4362575925)) (lf 17248919729) (lf 918844284810625040)) (node (node (lf 855771350710796430) (lf 107762542116932) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736542807803314182) (lf 7305739405685070168100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 17249067201) (lf 1008906383632285740))) (node (node (node (lf 13356032135) (lf 698136016963354636) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 1153018270757289992) (lf 61026049810471) (lf 61026049810471)) (lf 999917328870719638) (lf 3228003)) (node (node (lf 6420178585566483398790) (lf 1130533258775068692) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855654) (lf 107762072190996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7986815079) (lf 11678277678)) (node (node (lf 100615985504407) (lf 891803996086911014) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 135251742343216) (lf 4228309039) (lf 4228309039)) (lf 16443416757) (lf 1008906382290108440)) (node (node (lf 12148056197) (lf 138001997561926) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 9002902910864219226148) (lf 57730333745223) (lf 57730333745223)) (lf 3293449) (lf 13691633710))))) (node (node (node (node (node (lf 90117) (lf 139649654702126) (lf 90117) (lf 90117)) (node (lf 10847144912193109418018) (lf 1071965573368102982) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120437257) (lf 1107975676206186532) (lf 44535120437257) (lf 44535120437257)) (lf 3375377)) (node (node (lf 40133852274697) (lf 16845471756) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221903) (lf 7674737322161552801800) (lf 131403519221903) (lf 131403519221903)) (lf 1549287205854838808) (lf 3309929)) (node (node (lf 783713206178758790) (lf 10403102742) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 6493992585651732906004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7449927719) (lf 1144013272338382900)) (node (node (lf 118208171532435) (lf 137999850078246) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341855) (lf 12348883000) (lf 8523341855) (lf 8523341855)) (lf 69826975162455) (lf 139648178307096))) (node (node (node (lf 1335443) (lf 15033958464) (lf 1335443) (lf 1335443)) (node (lf 12416589989) (lf 138004547862616) (lf 12416589989) (lf 12416589989)) (node (lf 114362699776136) (lf 891809489148756016) (lf 114362699776136) (lf 114362699776136)) (lf 3227943)) (node (node (lf 13490069641) (lf 1130534357749841932) (lf 13490069641) (lf 13490069641)) (node (lf 11879702701) (lf 108861046964236) (lf 11879702701) (lf 11879702701)) (lf 17114587295) (lf 3391869)) (node (node (lf 79724190736521) (lf 1130534358420930582) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 7231862349700968775702) (lf 12953526455) (lf 12953526455)) (lf 7449976939) (lf 1835075)) (node (node (lf 31337759285257) (lf 936845489918836784) (lf 31337759285257) (lf 31337759285257)) (node (lf 869299194305118384) (lf 129756331606096) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577896633) (lf 7084324430306089467934))) (node (node (node (lf 13221568645) (lf 17047486590) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 1130538762373087342) (lf 15772016811) (lf 15772016811)) (node (lf 14027432137) (lf 114356189331536) (lf 14027432137) (lf 14027432137)) (lf 3359035)) (node (node (lf 86321394720901) (lf 891797947900542990) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308936883) (lf 6051198666989325418510) (lf 16308936883) (lf 16308936883)) (lf 1925351) (lf 116559172468752)) (node (node (lf 7748434236364146507923) (lf 1269848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 114360215797796) (lf 1564851) (lf 1564851)) (lf 16040943791) (lf 918828891647606800)) (node (node (lf 1269899) (lf 138001058037816) (lf 1269899) (lf 1269899)) (node (lf 1459221259480481796) (lf 747687705076613156) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1720444884563640382) (lf 117658348077086))) (node (node (node (lf 4764917767) (lf 891797947497889800) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 108860778528776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 134154714497172) (lf 3227975)) (node (node (lf 81604190059559036492267526) (lf 792718756500865044) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 6125057700878335901710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7852564517) (lf 10940039198)) (node (node (lf 1237015) (lf 1130512369127571492) (lf 1237015) (lf 1237015)) (node (lf 499757) (lf 134151559610406) (lf 499757) (lf 499757)) (lf 140753461969072) (lf 14228258832)) (node (node (lf 319523) (lf 1071964473856475204) (lf 319523) (lf 319523)) (node (lf 1035937878814244998) (lf 9076626836764408348708) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3162371) (lf 116561924161580)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911881727377460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 1130538759688732742) (lf 11745419399) (lf 11745419399)) (node (lf 57730333810761) (lf 9003074047650059616292) (lf 57730333810761) (lf 57730333810761)) (lf 3359007)) (node (node (lf 9740205143287027277830) (lf 792718755963994124) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8781505959783715651750) (lf 936823496263729160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1826971) (lf 3162479)) (node (node (lf 44531361898509) (lf 792718756635082774) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 891794097059708948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577847527) (lf 1144019869408149568)) (node (node (lf 6715326495144419672198) (lf 1130533259983028262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114341567) (lf 13154058308) (lf 17114341567) (lf 17114341567)) (lf 17114783987) (lf 112160790511646))) (node (node (node (lf 1409359877) (lf 116561924390984) (lf 1409359877) (lf 1409359877)) (node (lf 828759099600830600) (lf 138005219033176) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323589) (lf 1107982273275953200) (lf 130306155323589) (lf 130306155323589)) (lf 3375405)) (node (node (lf 1006739467) (lf 1130538755796418572) (lf 1006739467) (lf 1006739467)) (node (lf 12953460911) (lf 134149814779916) (lf 12953460911) (lf 12953460911)) (lf 17181712606) (lf 3441023)) (node (node (lf 114910844559501) (lf 11007123492) (lf 114910844559501) (lf 114910844559501)) (node (lf 1515701) (lf 9076536757075279380502) (lf 1515701) (lf 1515701)) (lf 7315693613) (lf 6420151563962208682000)) (node (node (lf 10330428896601853558792) (lf 138000521297968) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119024) (lf 15838576728) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 140753999134904) (lf 1008901984646184990))) (node (node (node (lf 11074183301) (lf 698139315229851656) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 7231763262812585050120) (lf 59926672416805) (lf 59926672416805)) (lf 14027399313) (lf 3375425)) (node (node (lf 112710479126669) (lf 137998239465486) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 90169483231246) (lf 1482805) (lf 1482805)) (lf 1925283) (lf 112161126023192)) (node (node (lf 99516339626131) (lf 15838961772) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 130852890460196) (lf 1466539) (lf 1466539)) (lf 140203773452463) (lf 95667175669776)) (node (node (lf 103364630364300) (lf 1130534360702631992) (lf 103364630364300) (lf 103364630364300)) (node (lf 117111747289221) (lf 7231916400593078714404) (lf 117111747289221) (lf 117111747289221)) (lf 9445881521099734106302) (lf 1008923974879068190))) (node (node (node (lf 11208302727) (lf 137997836812296) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 129751499767816) (lf 1433647) (lf 1433647)) (lf 65426915254295) (lf 3211601)) (node (node (lf 87420906365067) (lf 891797948303196180) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 738668410120208398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15906676901) (lf 900814494413422636)) (node (node (lf 30238650327059) (lf 1071946881670430756) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058205) (lf 107763951239216) (lf 12685058205) (lf 12685058205)) (lf 16577880275) (lf 7379409281792660979736)) (node (node (lf 1466531) (lf 1107993270875504708) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 882795693897973796) (lf 44535120453701) (lf 44535120453701)) (lf 3285391) (lf 7379508373079091216430)))) (node (node (node (node (lf 1335429) (lf 1008911881861595190) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 114359612014672) (lf 15503515783) (lf 15503515783)) (node (lf 114912455614661) (lf 7674674293757002055728) (lf 114912455614661) (lf 114912455614661)) (lf 3490079)) (node (node (lf 13490004103) (lf 891797947766325260) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959233624260750) (lf 6051198665889813790732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2056395) (lf 3162487)) (node (node (lf 26939175837705) (lf 1130511268676403222) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813337) (lf 101165136543766) (lf 31339772813337) (lf 31339772813337)) (lf 16577781927) (lf 1144024267454660680)) (node (node (lf 7896026205551489900678) (lf 1130537658029604902) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226783) (lf 114362497499206) (lf 12819226783) (lf 12819226783)) (lf 17114783959) (lf 123157517402166))) (node (node (node (lf 2483134469) (lf 139651399532616) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275464) (lf 134150821412968) (lf 101166882275464) (lf 101166882275464)) (node (lf 936861435992506508) (lf 140749837238328) (lf 936861435992506508) (lf 936861435992506508)) (lf 3309873)) (node (node (lf 7453250302387237781643) (lf 1130485979371716622) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 7305649320498383061004) (lf 11879686289) (lf 11879686289)) (lf 942181) (lf 734170311808974864)) (node (node (lf 936845489248256140) (lf 11812429872) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1515673) (lf 891795195497594902) (lf 1515673) (lf 1515673)) (lf 15906676941) (lf 7895891089861657165840)) (node (node (lf 101715094462601) (lf 1098975076504469552) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 130857722298476) (lf 1614019) (lf 1614019)) (lf 2089211) (lf 100066161770526))) (node (node (node (lf 1006706695) (lf 16845438984) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 82472499068936) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16309199059) (lf 3522881)) (node (node (lf 6346382602072256233604) (lf 1071941932995690510) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638464533) (lf 107761669537806) (lf 31339638464533) (lf 31339638464533)) (lf 7315726437) (lf 105564056289344)) (node (node (lf 117108525703317) (lf 16846323828) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056347) (lf 101166210285606) (lf 2056347) (lf 2056347)) (lf 16040960177) (lf 7896026197850478526480)) (node (node (lf 157234323775510) (lf 1130512371275055172) (lf 157234323775510) (lf 157234323775510)) (node (lf 8412670170696942895236) (lf 9076590807967389319204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2105599) (lf 1008901985585709100))) (node (node (node (lf 13355835527) (lf 1071941932593037320) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 7231916385199915925512) (lf 61026184060967) (lf 61026184060967)) (lf 135804653068487) (lf 3514795)) (node (node (lf 96217938927759) (lf 85222083985428) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508503) (lf 90169885884436) (lf 65424767508503) (lf 65424767508503)) (lf 1099008066820014244) (lf 13087637548)) (node (node (lf 100615582834835) (lf 1130504672680280102) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592303) (lf 129754184122416) (lf 4362592303) (lf 4362592303)) (lf 16443662517) (lf 1008905282778464280)) (node (node (lf 12148121765) (lf 936857584546742342) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 891802892078989348) (lf 48933703852103) (lf 48933703852103)) (lf 3178761) (lf 1008906383766503470)))) (node (node (node (node (lf 1335431) (lf 1008923976489680950) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 1130537660848177232) (lf 11879637157) (lf 11879637157)) (node (lf 114362699792580) (lf 7305793455477668479024) (lf 114362699792580) (lf 114362699792580)) (lf 3309861)) (node (node (lf 10268778629) (lf 137998105247756) (lf 10268778629) (lf 10268778629)) (node (lf 35737416622097) (lf 91268860657676) (lf 35737416622097) (lf 35737416622097)) (lf 17114603743) (lf 3449251)) (node (node (lf 10035244958226898321416) (lf 137998776336406) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12416639157) (lf 10067181590) (lf 12416639157) (lf 12416639157)) (lf 1621353597059760200) (lf 14228750499)) (node (node (lf 31337759301653) (lf 882802294390292528) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806208975238779568176) (lf 135253218738246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577650871) (lf 1835164))) (node (node (node (lf 4630814725) (lf 123159665279062) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 1130534364192292972) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 107759119564868) (lf 1712209) (lf 1712209)) (lf 3424567)) (node (node (lf 9887652990688889487364) (lf 1130494775464869902) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1466419) (lf 8781388846397831544844) (lf 1466419) (lf 1466419)) (lf 1925349) (lf 774708755769425936)) (node (node (lf 1543675923) (lf 16845930564) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 96768029491236) (lf 1548467) (lf 1548467)) (lf 1957999) (lf 7084261372214724771856)) (node (node (lf 101165338624136) (lf 882806692436803640) (lf 101165338624136) (lf 101165338624136)) (node (lf 1613893) (lf 6789149506826970382372) (lf 1613893) (lf 1613893)) (lf 2089087) (lf 109961766567966))) (node (node (node (lf 1543626759) (lf 828747552714588168) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577741) (lf 91268592222216) (lf 130304007577741) (lf 130304007577741)) (lf 117112149942421) (lf 3293509)) (node (node (lf 7527046286980775231620) (lf 1130538755930636302) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973625493) (lf 129751902421006) (lf 101716973625493) (lf 101716973625493)) (lf 7852630117) (lf 139648916750462)) (node (node (lf 117110136348821) (lf 792723704772952100) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 11140792358) (lf 4362575917) (lf 4362575917)) (lf 15906513073) (lf 109960827043856)) (node (node (lf 999886538786652302) (lf 138001863344196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821732469624815622) (lf 828752497295687716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2105569) (lf 105564659515436))) (node (node (node (lf 7305658333200028598407) (lf 698139315498287116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 7305793433487435923464) (lf 34637770711055) (lf 34637770711055)) (lf 1108007568553951382) (lf 3178857)) (node (node (lf 711647915559436422) (lf 1071941933398343700) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104730989123407855638) (lf 9932963860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274567) (lf 13087653934)) (node (node (lf 118208171548823) (lf 1130512369261789222) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 107764488110136) (lf 4228309023) (lf 4228309023)) (lf 1103514964915290292) (lf 1008911879848329240)) (node (node (lf 15369412773) (lf 108862053875782) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 9076689887159191650340) (lf 48933166964745) (lf 48933166964745)) (lf 3326217) (lf 123158993944622))))) (node (node (node (node (node (lf 155653) (lf 1144037462332391470) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 1130534361642156102) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 1098968476817358884) (lf 57730333745221) (lf 57730333745221)) (lf 3457297)) (node (node (lf 9739988966106397196292) (lf 738675560435449868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131404458746023) (lf 891787498916200456) (lf 131404458746023) (lf 131404458746023)) (lf 1827027) (lf 3342697)) (node (node (lf 1187857) (lf 738675561106538518) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 6789140490831622602772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7986798663) (lf 900825489529700416)) (node (node (lf 100615985488007) (lf 91269867831334) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 134152767569976) (lf 12953575607) (lf 12953575607)) (lf 69826975162423) (lf 123159530635288))) (node (node (node (lf 7158066364012550996100) (lf 139650862661696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 130852286480472) (lf 11879620745) (lf 11879620745)) (node (lf 15772262603) (lf 891809490222497840) (lf 15772262603) (lf 15772262603)) (lf 3260711)) (node (node (lf 13490135177) (lf 1098963530625744908) (lf 13490135177) (lf 13490135177)) (node (lf 12953460911) (lf 114358605185036) (lf 12953460911) (lf 12953460911)) (lf 141302345490641) (lf 3416479)) (node (node (lf 114908697059469) (lf 1130537656955863062) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639129) (lf 7305649325995941199894) (lf 12416639129) (lf 12416639129)) (lf 16040960235) (lf 1835203)) (node (node (lf 48929945329673) (lf 96767425839152) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595545776) (lf 130855843250256) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17249001657) (lf 94568603549726))) (node (node (node (lf 10000375941) (lf 698134917183275016) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1130538762775740532) (lf 1417261) (lf 1417261)) (lf 15101206733) (lf 3391803)) (node (node (lf 95117487743109) (lf 1130512367651176462) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 82472901722126) (lf 12282388627) (lf 12282388627)) (lf 1892547) (lf 963859940119330832)) (node (node (lf 1220629) (lf 2056280) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 11006574628) (lf 1564843) (lf 1564843)) (lf 17114718439) (lf 1008900884195016720)) (node (node (lf 103914386137229) (lf 138001058168888) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 9002758795676143108132) (lf 117111747322053) (lf 117111747322053)) (lf 140204310388959) (lf 15033679902))) (node (node (node (lf 4765048839) (lf 1130512367248523272) (lf 4765048839) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 114358336749576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1761367) (lf 3260743)) (node (node (lf 9961376916589078724614) (lf 1130504671472320532) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9002857885867424759972) (lf 6789140487533087719438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6778560549) (lf 123156242350110)) (node (node (lf 30238650343447) (lf 90170356072484) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559221) (lf 135251071254566) (lf 12953559221) (lf 12953559221)) (lf 140753327751344) (lf 117657408552976)) (node (node (lf 1351843) (lf 1130534361507938372) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 1153022670682914852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3187075) (lf 123158993928236)))) (node (node (node (node (lf 1106053) (lf 123158993993780) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 140754334302278) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 9076861023945032040484) (lf 48933703852041) (lf 48933703852041)) (lf 3408159)) (node (node (lf 9740205143287027277828) (lf 828747552983023628) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8781442908838841073806) (lf 74773770731528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1728715) (lf 3285391)) (node (node (lf 26939175854089) (lf 1130500273559961622) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653868811560468630) (lf 90170020102166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040911047) (lf 112163609403464)) (node (node (lf 7895918115861830975622) (lf 1071947981182058534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292335) (lf 13154189380) (lf 12819292335) (lf 12819292335)) (lf 16577880279) (lf 123155906789406))) (node (node (node (lf 2483101701) (lf 14228717640) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275492) (lf 129752774836328) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912724033677) (lf 140749300367408) (lf 114912724033677) (lf 114912724033677)) (lf 3391789)) (node (node (lf 9597722763) (lf 698139315632504846) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 6125057699778824273932) (lf 11879702673) (lf 11879702673)) (lf 140752589668560) (lf 3506559)) (node (node (lf 792713258540826760) (lf 16845668388) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953526425) (lf 7305658333195195957270) (lf 12953526425) (lf 12953526425)) (lf 1639370194860933164) (lf 6715299469142098378768)) (node (node (lf 10330573028832560988168) (lf 1062946279485440048) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620096901296) (lf 2097240) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16510779576) (lf 7379508364282998194206))) (node (node (node (lf 13221666949) (lf 1130484879457419272) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 7305550239107557474312) (lf 59926672416781) (lf 59926672416781)) (lf 15101206673) (lf 3408193)) (node (node (lf 95118293049477) (lf 85221681463310) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 91268994875406) (lf 31339638579237) (lf 31339638579237)) (lf 1990819) (lf 89620802142238)) (node (node (lf 117108525670547) (lf 16846258284) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056371) (lf 134151425392676) (lf 2056371) (lf 2056371)) (lf 1144045712696983726) (lf 7895990169053459496976)) (node (node (lf 846763051944411276) (lf 1130537659237564472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172896167502018) (lf 7305703376888051138596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9445881521099733975230) (lf 1144037461258649630))) (node (node (node (lf 13355786375) (lf 137997836943368) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 130851011411976) (lf 26941189349415) (lf 26941189349415)) (lf 65426780905495) (lf 3244369)) (node (node (lf 96216999387275) (lf 1130512368053829652) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 738668411193950222) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 112161730093100)) (node (node (lf 47832447049751) (lf 1098968479434702884) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 108863462883376) (lf 12684992669) (lf 12684992669)) (lf 9224480056519836713138) (lf 1008900884731887640)) (node (node (lf 1351717) (lf 1130538759554515012) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 9002893903664964468772) (lf 48933166964805) (lf 48933166964805)) (lf 3293443) (lf 98967723868206)))) (node (node (node (node (lf 1597573) (lf 109963377180726) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 1062963871671484496) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 828759094365454384) (lf 110514274869385) (lf 110514274869385)) (lf 3178789)) (node (node (lf 84122371432581) (lf 1130512367516958732) (lf 84122371432581) (lf 84122371432581)) (node (lf 1450033) (lf 82472767504396) (lf 1450033) (lf 1450033)) (lf 1663131) (lf 3252619)) (node (node (lf 44531361882121) (lf 891797948437413910) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558553) (lf 107762206408726) (lf 35737953558553) (lf 35737953558553)) (lf 15503777959) (lf 1671331)) (node (node (lf 7896026205551422750854) (lf 1107976778201088038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 13288276038) (lf 17114325167) (lf 17114325167)) (lf 17114783927) (lf 123158188490816))) (node (node (node (lf 4630618117) (lf 14362968150) (lf 4630618117) (lf 4630618117)) (node (lf 101166882259080) (lf 138005084799080) (lf 101166882259080) (lf 101166882259080)) (node (lf 1062963875027697804) (lf 891820484265033796) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3391797)) (node (node (lf 1155085) (lf 10403037198) (lf 1155085) (lf 1155085)) (node (lf 12953460881) (lf 738667310608580620) (lf 12953460881) (lf 12953460881)) (lf 843843) (lf 684626312694005776)) (node (node (lf 936845489248256136) (lf 16845766704) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 417835) (lf 891795196571336726) (lf 417835) (lf 417835)) (lf 15906676909) (lf 774704907478728720)) (node (node (lf 84122707067016) (lf 1130537658700693552) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 134156257230956) (lf 1630403) (lf 1630403)) (lf 2056435) (lf 1008906382692761630))) (node (node (node (lf 1543577607) (lf 738675560167014408) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 6124994647185017716744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14295916691) (lf 3178821)) (node (node (lf 7526974222789667537028) (lf 1130534357884059662) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325255864357) (lf 108861181181966) (lf 64325255864357) (lf 64325255864357)) (lf 7852597349) (lf 13691543708)) (node (node (lf 117110136316053) (lf 16846340214) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150015983770) (lf 107763280150566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040730801) (lf 1008906381753237520)) (node (node (lf 157234323775502) (lf 936856485035114564) (lf 157234323775502) (lf 157234323775502)) (node (lf 8412670172895966150788) (lf 1153018272636338212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 17249067233) (lf 7379508371979579588652))) (node (node (node (lf 11208417415) (lf 1107970729612066824) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 7305703361494888349704) (lf 61026184060943) (lf 61026184060943)) (lf 135804116066455) (lf 3162467)) (node (node (lf 96217938911371) (lf 137998642118676) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 91269397528596) (lf 65424633159703) (lf 65424633159703)) (lf 1892455) (lf 810743601377476654)) (node (node (lf 118207768879251) (lf 882796796832153638) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592287) (lf 130853695766576) (lf 4362592287) (lf 4362592287)) (lf 16443547861) (lf 7379517368183718068248)) (node (node (lf 11611185285) (lf 1130517868967493702) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 891802893152731172) (lf 57729796874311) (lf 57729796874311)) (lf 3211529) (lf 105564793733166)))) (node (node (node (node (lf 1597575) (lf 1144037462869262390) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 1130538760359821392) (lf 12416508069) (lf 12416508069)) (node (lf 936859236700815496) (lf 882802289893998640) (lf 936859236700815496) (lf 936859236700815496)) (lf 3326245)) (node (node (lf 13490004101) (lf 85221547245580) (lf 13490004101) (lf 13490004101)) (node (lf 35737416605713) (lf 96766418878476) (lf 35737416605713) (lf 35737416605713)) (lf 15101321375) (lf 3187075)) (node (node (lf 10035389073414974177288) (lf 85222218334230) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12416639157) (lf 6125057705276382412822) (lf 12416639157) (lf 12416639157)) (lf 1621353597059760200) (lf 15034056739)) (node (node (lf 31337759301641) (lf 1130511270421233712) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568176) (lf 17181491270) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 140204310192311) (lf 123159664885846))) (node (node (node (lf 9463472261) (lf 139653010784382) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 1099008061853302892) (lf 11611234443) (lf 11611234443)) (node (lf 22549241928) (lf 936857580050448454) (lf 22549241928) (lf 22549241928)) (lf 3178809)) (node (node (lf 86321394720907) (lf 792718756098211854) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 9002749775282748817420) (lf 3691421747) (lf 3691421747)) (lf 1990885) (lf 783715955024183312)) (node (node (lf 10134659219) (lf 13288824902) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 101166076067876) (lf 1548459) (lf 1548459)) (lf 13503584176538450182190) (lf 7379409277394614468624)) (node (node (lf 1286299) (lf 1130511270958104632) (lf 1286299) (lf 1286299)) (node (lf 1459221259681833026) (lf 7231871364596804927524) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1720444884563640382) (lf 116561924046878))) (node (node (node (lf 2617368583) (lf 1130504670667014152) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 96766150443016) (lf 103915460010125) (lf 103915460010125)) (lf 134704470204565) (lf 3342661)) (node (node (lf 7527046286980976582788) (lf 738675560972320788) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 130851414065166) (lf 134702591025317) (lf 134702591025317)) (lf 7315693637) (lf 774708756708950046)) (node (node (lf 6641530511650192507012) (lf 828752501791981604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532541) (lf 11140923430) (lf 532541) (lf 532541)) (lf 17248690353) (lf 7896107262643771342864)) (node (node (lf 999903581552459926) (lf 107762542248004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023060679) (lf 828752498369429540) (lf 127008023060679) (lf 127008023060679)) (lf 2105537) (lf 1008911881190506540))) (node (node (node (lf 1122313) (lf 1130484879725854732) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 7674728314962298044424) (lf 61026049777679) (lf 61026049777679)) (lf 1108003719927611542) (lf 3211625)) (node (node (lf 783705509597364358) (lf 1130534358286712852) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 129752305074196) (lf 101717107859607) (lf 101717107859607)) (lf 7047274535) (lf 864790095440904244)) (node (node (lf 118207768879239) (lf 936839992360697894) (lf 118207768879239) (lf 118207768879239)) (node (lf 8523341879) (lf 108863999754296) (lf 8523341879) (lf 8523341879)) (lf 2023543) (lf 109961363914776)) (node (node (lf 125906229502117) (lf 138001997692998) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1153030367264423972) (lf 57729259986953) (lf 57729259986953)) (lf 3244301) (lf 14228504622))))) (node (node (node (node (node (lf 286727) (lf 1008906384169156660) (lf 286727) (lf 286727)) (node (lf 10847144912192639614982) (lf 1130537660177088582) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 1107975676206317604) (lf 48933166948361) (lf 48933166948361)) (lf 3277079)) (node (node (lf 9740205138888510980100) (lf 747682759690207244) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 891787499989942280) (lf 131403384938639) (lf 131403384938639)) (lf 1827019) (lf 3195245)) (node (node (lf 9346855575561) (lf 747682760361295894) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 7305649324896429572116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7986798631) (lf 112163072270400)) (node (node (lf 118208171532423) (lf 137999850209318) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 108864805060676) (lf 12953575599) (lf 12953575599)) (lf 69826975031351) (lf 1008923974476415000))) (node (node (node (lf 1089541) (lf 1144037463540351040) (lf 1089541) (lf 1089541)) (node (lf 12416491657) (lf 138004682096728) (lf 12416491657) (lf 12416491657)) (node (lf 13758980235) (lf 1153030368069730352) (lf 13758980235) (lf 13758980235)) (lf 3309863)) (node (node (lf 7379382255801213173892) (lf 1130537656284774412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702673) (lf 9395961868) (lf 11879702673) (lf 11879702673)) (lf 140752589668560) (lf 3359103)) (node (node (lf 114908697059465) (lf 1130538756467507222) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515703) (lf 738672808166719510) (lf 1515703) (lf 1515703)) (lf 1941613) (lf 17046986878)) (node (node (lf 48932092846101) (lf 138000521166896) (lf 48932092846101) (lf 48932092846101)) (node (lf 1153027620231151800) (lf 134154378182736) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17248985273) (lf 1008900885134540830))) (node (node (node (lf 11074117765) (lf 698136016694919176) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 76974940848136) (lf 59926403964965) (lf 59926403964965)) (lf 14027432081) (lf 3506491)) (node (node (lf 112709673787525) (lf 936833944174329870) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308953267) (lf 6051207674188580175886) (lf 16308953267) (lf 16308953267)) (lf 1892515) (lf 1144003925214478352)) (node (node (lf 86321931657363) (lf 1269864) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564827) (lf 11006705700) (lf 1564827) (lf 1564827)) (lf 16040911023) (lf 6715398548333900709904)) (node (node (lf 86321998758028) (lf 1130533261190987832) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377215173) (lf 9076545771971115532324) (lf 125908377215173) (lf 125908377215173)) (lf 140204310388927) (lf 139648580960286))) (node (node (node (lf 9597689991) (lf 936833943771676680) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486540) (lf 9127526408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 65426915254343) (lf 3293511)) (node (node (lf 9961448974183116652550) (lf 882790749048438804) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 7231862345302922264590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16443613413) (lf 783720904101576748)) (node (node (lf 47830836387863) (lf 90170356203556) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559197) (lf 17181229094) (lf 12953559197) (lf 12953559197)) (lf 7986913395) (lf 15033565200)) (node (node (lf 1368227) (lf 1098986071620747332) (lf 1368227) (lf 1368227)) (node (lf 1035945575395639430) (lf 7305793448880598712356) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3195139) (lf 15033794604)))) (node (node (node (node (lf 1138821) (lf 15033860148) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 114359611883600) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 1153051257985663012) (lf 57729796874249) (lf 57729796874249)) (lf 3440927)) (node (node (lf 9731907719) (lf 882790748511567884) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959783715651726) (lf 78074720927756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 2056403) (lf 3342703)) (node (node (lf 44531361898505) (lf 1130504671606538262) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515577) (lf 91269531746326) (lf 1515577) (lf 1515577)) (lf 16040911015) (lf 13423108168)) (node (node (lf 7896026205551489900690) (lf 1130534359494672422) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12819292319) (lf 129755526299716) (lf 12819292319) (lf 12819292319)) (lf 16577880247) (lf 112161730035756))) (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (node (lf 96768164659336) (lf 130852286480488) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323533) (lf 891813888269008952) (lf 130306155323533) (lf 130306155323533)) (lf 3211569)) (node (node (lf 13624254603) (lf 1130484879860072462) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 6789140486433576091660) (lf 12953460909) (lf 12953460909)) (lf 17181712592) (lf 3539327)) (node (node (lf 936828446616682632) (lf 11141341222) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1581241) (lf 792716003695263766) (lf 1581241) (lf 1581241)) (lf 15906726093) (lf 7379382255796850196496)) (node (node (lf 84122774184073) (lf 1130533260654116912) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 15838576744) (lf 565315) (lf 565315)) (lf 17181884600) (lf 98966650126366))) (node (node (node (lf 13221798021) (lf 1130485978969063432) (lf 13221798021) (lf 13221798021)) (node (lf 33538124849165) (lf 639585919782993928) (lf 33538124849165) (lf 33538124849165)) (lf 1008921229187940496) (lf 3440961)) (node (node (lf 112710479093893) (lf 137998239596558) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 96766553096206) (lf 31339638579221) (lf 31339638579221)) (lf 8929278100447367282850) (lf 95668451639342)) (node (node (lf 86321931657349) (lf 15973179502) (lf 86321931657349) (lf 86321931657349)) (node (lf 1400987) (lf 135250937036836) (lf 1400987) (lf 1400987)) (lf 17248936173) (lf 1008901983706660880)) (node (node (lf 1302559) (lf 1130538758749208632) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 792723700276658212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9445881521099197104318) (lf 918829993038299180))) (node (node (node (lf 10134610055) (lf 1062934733338279944) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 134149546344456) (lf 26941189349391) (lf 26941189349391)) (lf 135804116164807) (lf 3277145)) (node (node (lf 87420906365063) (lf 936833944576983060) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772698647) (lf 9076536752677232869390) (lf 31339772698647) (lf 31339772698647)) (lf 16443547813) (lf 112163273670700)) (node (node (lf 84023517546404981246148614) (lf 792724804284579878) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 114361021104176) (lf 1564735) (lf 1564735)) (lf 2007157) (lf 7379481339386699038744)) (node (node (lf 10773348923200854310916) (lf 140750642962500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259987013) (lf 9076680879959936892964) (lf 57729259987013) (lf 57729259987013)) (lf 3350935) (lf 1008905284254859310)))) (node (node (node (node (lf 1138823) (lf 123158994010166) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 1071971070926241872) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 828759095439196208) (lf 114912455614601) (lf 114912455614601)) (lf 3195173)) (node (node (lf 9731907717) (lf 936833944040112140) (lf 9731907717) (lf 9731907717)) (node (lf 35737416622125) (lf 675616915825278988) (lf 35737416622125) (lf 35737416622125)) (lf 1126021966727823514) (lf 3277175)) (node (node (lf 44533509398541) (lf 1130512368188047382) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953542169) (lf 108861718052886) (lf 35737953542169) (lf 35737953542169)) (lf 1108016365720617126) (lf 1671235)) (node (node (lf 1253401) (lf 1130538757541249062) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 13288407110) (lf 17114325151) (lf 17114325151)) (lf 16577781975) (lf 13423050824))) (node (node (node (lf 2483200005) (lf 1835212) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 135250333057128) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 936856480538820676) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3359031)) (node (node (lf 24740152582149) (lf 738675560569667598) (lf 24740152582149) (lf 24740152582149)) (node (lf 1581233) (lf 738667311682322444) (lf 1581233) (lf 1581233)) (lf 106994141370981130044981282) (lf 89620667826192)) (node (node (lf 936845489248239752) (lf 16845832248) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1414164371881738282) (lf 82470352125974) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 15906480301) (lf 6346391609265000529936)) (node (node (lf 101165338640532) (lf 1107982275759226928) (lf 101165338640532) (lf 101165338640532)) (node (lf 1663171) (lf 135255768875116) (lf 1663171) (lf 1663171)) (lf 2056427) (lf 105563719991326))) (node (node (node (lf 2617319431) (lf 747682759421771784) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 7305586267904576503816) (lf 97318390243469) (lf 97318390243469)) (lf 14430134419) (lf 3195205)) (node (node (lf 7527046280383705464964) (lf 1098963530759962638) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987297813) (lf 114358739402766) (lf 64324987297813) (lf 64324987297813)) (lf 7047258181) (lf 13691805852)) (node (node (lf 99516339626117) (lf 2097307) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 108862791794726) (lf 1548349) (lf 1548349)) (lf 17248919761) (lf 1008911879311458320)) (node (node (lf 122606218043535) (lf 1130517868833275972) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 7231952429390097743908) (lf 1630279) (lf 1630279)) (lf 17249067233) (lf 1008905284120641580))) (node (node (node (lf 13355901063) (lf 1130538755527983112) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 792708308187611144) (lf 25841409253391) (lf 25841409253391)) (lf 1108007568553951430) (lf 3195235)) (node (node (lf 96217938911367) (lf 137998642249748) (lf 96217938911367) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 101165002326036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7449944167) (lf 864786796906020910)) (node (node (lf 87421443301511) (lf 1130511269750145062) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523358271) (lf 134152230699056) (lf 8523358271) (lf 8523358271)) (lf 16443547829) (lf 7896026202248525037592)) (node (node (lf 15369347237) (lf 108862053744710) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 8707755005684329529380) (lf 44535120453641) (lf 44535120453641)) (lf 3227913) (lf 1008911881324724270)))) (node (node (node (node (lf 1204363) (lf 109964048269376) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 10402725976) (lf 11208532105) (lf 11208532105)) (node (lf 110514207752328) (lf 882802290967740464) (lf 110514207752328) (lf 110514207752328)) (lf 3162407)) (node (node (lf 10268844169) (lf 1062934733606715404) (lf 10268844169) (lf 10268844169)) (node (lf 1369121227842879504) (lf 101164465455116) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 17114587351) (lf 3219847)) (node (node (lf 10035389090457605750792) (lf 137998776467478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953526455) (lf 6493992586751244533782) (lf 12953526455) (lf 12953526455)) (lf 197919140266056) (lf 1835043)) (node (node (lf 48929945346057) (lf 891809493645049904) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047702584) (lf 13959364688) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9372058511608756486326) (lf 139653010391166))) (node (node (node (lf 10000343173) (lf 1835220) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 1130537662727225452) (lf 15772000427) (lf 15772000427)) (node (lf 184723389874192) (lf 936857581124190278) (lf 184723389874192) (lf 184723389874192)) (lf 3211577)) (node (node (lf 95118293049483) (lf 882790748645785614) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282405043) (lf 9076536751577721241612) (lf 12282405043) (lf 12282405043)) (lf 1876163) (lf 112163273441296)) (node (node (lf 12013723795) (lf 16845946950) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 107763145932836) (lf 1548443) (lf 1548443)) (lf 1648378493627318318) (lf 86871082516496)) (node (node (lf 1302683) (lf 891813891691561016) (lf 1302683) (lf 1302683)) (node (lf 11953940559313576148996) (lf 7305658340891777351716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 210015244697662) (lf 123158993813534))) (node (node (node (lf 4764852231) (lf 882790748243132424) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 101164197019656) (lf 130303739076749) (lf 130303739076749)) (lf 134154714497220) (lf 3162439)) (node (node (lf 1171471) (lf 747682760227078164) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 134149948997646) (lf 134702859460757) (lf 134702859460757)) (lf 7315693605) (lf 810737553727979550)) (node (node (lf 7822122132367603810436) (lf 882795697320525860) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 129753513033766) (lf 4094074925) (lf 4094074925)) (lf 140753462198448) (lf 13691387920)) (node (node (lf 999903581552459918) (lf 138001863475268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1035945575462789314) (lf 8707691955289546227748) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17248821441) (lf 918844286689673260))) (node (node (node (lf 13745036271623) (lf 698140415009931276) (lf 13745036271623) (lf 13745036271623)) (node (lf 97318524477583) (lf 882780299661443080) (lf 97318524477583) (lf 97318524477583)) (lf 1108007568553853078) (lf 3228009)) (node (node (lf 783713206245908618) (lf 1130538756333289492) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669479) (lf 134150351650836) (lf 135802102669479) (lf 135802102669479)) (lf 7986864231) (lf 112162266964020)) (node (node (lf 118209782161559) (lf 1130517866820010022) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243487) (lf 114361557975096) (lf 4228243487) (lf 4228243487)) (lf 69826975260759) (lf 13691453464)) (node (node (lf 8412526040113556504708) (lf 1062958374113345606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 90166933520420) (lf 48933703852101) (lf 48933703852101)) (lf 3162383) (lf 117659421818926))))))
set_option maxRecDepth 524288 in
private def p18976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1472668c5fb0c9219a41ec4ccf8a16167c264854c999b18f433d4b0f84e60812270c3af09c20f0223fc3b5082a2c3a23ec47d090a11fa665c07919053326228847a98b315a427684ce82df0ecc62c400580aa05bc0028088998f0bd41ef46858c921a1428c4cc58a0a11b41ed4cc3996a016434180890bf319c42fc430b8a2201b41f2430986120d0c185403783c200da1efc1e307bd33060f182f1040e2d8428f4cbf8c4632f634a860099770044006818a997300340c643df89fa0184103419b876a0f7a09dc1e30276066c177820702de1894303c68d0c0d0bae03983e285d30bac19d82e889531264254419382a6118a0c7c1930032063a64ac5951929057609e815c996f11246554cb589f61472659c4f103fd116e22d8496996315342b04caf876613c40ff814b02b6009406083d4995b0e341814cab8bb612ba654c13d0319329e3248684994b13f40328ca38a3a328633d869d0cbe0f620f7c1e1006609440f74c9f815a035a10cc1e70a26086234dc32f05010bee17d86ab0c771a6c31d41cb837a072a2b6c1c3037a0352229c4530ad9327605680fa96a301645a84c9b85e2081a64cc01b099d325e28483d987620f62643c3b100ca0f6a639c1e70a1e133a5cdc20716f331542f94b75810e185e30b8b718d3e17d25b6c67f0c631a543184b6b8a362d9e1028b6198aa19ea5a8c3b107b2021c588c65f0d3a17ca587c04307a515ae26785b50ad6125a562c3730739240e1ae85b88eeb0ebc1df463d8d3a197a304c1e103dd17a61d784d708020efa01bc2d309b200dc0f845e789ae101428e44718632187c34e863c81bb128c1cb85ce81b3036400780dc875b0f1421943ab86f605940e9428386e62de20eec1bf03b90a061d68339075509fe02683ce8437002c2f485e6810301dc04041018d361822040c3b508ea14441f3400989ee147a003c05500ae01640298081022a044c0048b9315aa2c5c5b68b5704fe040427a800683af13640f74007972e001c000821b08e104060288b9703ce001c000821904360c045a08b9b09b213e40eb40098226041402a805700a601441da800912062b145878b1104fe145408083e718ea12841c781dc80130ed40898115020a015c029805100120a0c5b78ad716b20a0428a8c7318e90a0e00481130102041402b805300a21dd4140828316c214346438c8b08262d52141c051192e155456e428185022b341418b6085030a0413f8adc8eeb2b3c5a88b75050e325a004c113022a020402b805300a2001c000800916de2b5c5ac827f18ea2e8417e8301043613dc5a184d90a3a19f42f4861703de09445d1807f8ab216ba004c10500ae014c0288b6b00122d7403f8c9715b101fe13f8ad880130ed4004807f0102041402b805300a22d9c5b88acd190e04045aa841307c206240bd877496e30414028851516e2325e63a8515076a31ce080818907cd2d9e5b5808100ae014c639855d16cd31ce13f851500a22dc6645841318e62b4a5b5c1130102015c0288b510a2a322c5b8841309ee31a45b54c958722172a22cc459092d32161638354973315e42d64b7986ba0e8231fc61d0c7d19be34e867a8bd717ac337848296cb04f40c845d18b661742320c68d0c810026089805500ae014c02882ed16ca00245628b0f162209fc63a4b6585da044c08a808100ae01640298051000e00045c98ad516da2d5c13f81e7043213d410d8b9708e32d0426c81d78a3a19f42f4861703de09442ad8b9880130454040810500ae014c02883b516f22d644978acd1262002408080fd03ae02c46438b5508260f84238849680132de402b8051022a2d640298acd16ba044c5a8808104d60a0c5b08c87190a104c645855b0a222d7c0048b64990f01445ae83b5192a0f9c2888c86992b2d7423a8c87990e2d925bcc2ed02260454029805118ea2de45b7827f15ad2de602882ed18ea1454089805700a62de4642841319152de6176805118ea02040298b79050209fc56e8c7315b12de628a83b50226020402883e716e211d46438b7899270ecc0f2804f00491a2e2f2851c8ceb235446984968bcb187433e453d89e2013c1e8400989fe002400384d30a46147433d85e50cea1a2c25b85810a79196e338865a8c3b1a7c30b45ef8bde1872648c0250167070c0594c8f8d1a19ba646c3b507c1322e1da83e299070ed46414c89865a22f2643c4f918d132165698b6b04fe2d52641c51507c532060f3821898ff04f40c54c7d82b205340124c7b8a2231e61da83e698ef0ed428a83e698eb079c28a82188cb319642fec6950bf931ce27b8c6898db06f463646898d2a1a22638c69f0cad31be004800109ba14b41df86890d2a1962316c6a50c5931b61b381ca98d7196c338861a8b9716cc2e54c698012000426b83bf0a3a319e32b869f0cf90cb60df81c301f50a96152832c874708ec145432d865a0e8a632c1e903d60d52631c23b04cd18d6352863498c30edc1dc849698bf0dac0a88c4498bb072c0e3836b02c1316e19281b898b313b41e94c578c2a315634e861e81ff03fc00b81008ca71abc1ce85f18be2194a629c13d0049077e0df81de98a3114423146a38d4a1a8a627c64b0c171aa430546738d5a184e33986128d4f1aa4353436586ca0e8a626c3a118971a9c354864a989306f40688c4786da072a0e4c1bd02a60722622c1bd0391) (ReplayFast.packedGroup 6 0x86c17682f103222fec09c85ed0d06147426a8bfd0b422fe210dc0310e5a0174055810b1a36188410d8139031a073c31140e580ba02ac0858c9719aa198c1768cbd031e073c07241418452025404980a5014602745a18415028119566a2865518aa002c68d813919230bb40c84141876a0504684813d195206441c78c790102077c2638d3d090e3242684caf3167a1cc60d38b44828334241da86b3028206340c88025071e02040ef8d3d090e02ca0a0c13d028211843984d4789aa14726a2c0350bd134762348aea965719ec62a8d1a8ea7135c354472d89fa14245fa46698e5a059c3a940e784e2039a074c11101d10256660866901292c165eb8b0517ba34a45ed4b238582050a334ccc10cd22d0a590c4fb00be00d433785e8812b02545868b411a3a2d12290cb2916422c8c5958b1d09ae0174352451f8cf612c629084b10a3d34fe24e81da82df11740b74cc180da32324b1c42701650c364b08963092d06ce1a5830c812b025403481b3002206440c6838f1686010c01e8cc103be121c2198828812b2d0c0d98043007a330404a875b1a132b2c0858a98998301a46604d0798ce32fa660cc8d1a0e2fd42008be68c4701740728cbd0c46346c66f84fd17e906ce5a18cc11a1206ca681ccbf09ae00e421fc67d18e21dd20d9c069191a06cc05381051a7e340c1108ae517ba2f6402f84fb07b2198c322843e9a07323468141b383662cf269fc229167934260348d091685344602e8d109a5f13f41024cbf89ae146a074c05d04e2081465f80e899ab325c66a8cde998333045a14d258b6215a42d74cc1998201a4684cc8d0cd1341e1fa83eb17d5340e5658b4116722cec67fc05f0c5133066608acb168e2d04678c05f198b13ec6624cc180d21a7c6608acb168e2ce45a7805d195d33662ee8280998702f40124bff893a077a073c0e7197e0812334ccc317e60fd45ff4629992e142413886690c520812662c3d90c7a19ec28f4cc388160fcc5fa4cc18a2a0f92657c4fd198131761fe8cc298b307946574b6b837a3172354c4fd16d50efe1d783be8d4b13f469245018a02336234ec0571a0d1a660328cfe8d2f0ecc69f469587f23422348c0531a211a3617886988cf3015c66e467187663162336c06519e10ec61d88cc483c3019468141d783c2075a0f8c1e103e10ef61d783bc87870ebc1e1420183c608021edc3b107b508160f182048407078c1014649880a34ba2fdc6490bf517b633885ec8ccf19c433346058d2218122f1c6a50bc518de35486368c8f1a3434b46458d2a19b2005c69d001512de33c84b6866f191c19b45e38c8a0cda005c5e3001517b62f6800a9a8714340cd4ced80be33b266fc06519bd0c2e1da830a99d30fec67442eb876a0baa659c1e51965114e2da845283df137c0f74c9780ca325a13fc3b304fd311e0de8c46828707040a145c98b6617222e6c5b30b99173e2d985ce88530edc21441c7837a071a0e6c1bd039907fe0f281fe879f0ecc1e743d587660f521f2c3b507c9076e0df81da83b306fc0ec43d187660f421e6c3b307991a7e288869e81bb16cc06e4c7580f231d229ec3b30a79350602f806515c534fe21683d09a7b0d2c1a283049a7705c40124d29880a34a269cc5690b3d09a626b820789fa078c691820684cb099419e82689a6f10546454d3580da31e2699c40507810f861da846507c10f9e1da83e69a6302ac0734d2f80720f02696c50d1915335e27c8d23198d19be66b83d88c3f13ec30f866f196933be2748cee8cbf0b2c0b046298c9218a230fc1e30762187c32f820707b60bb423281908c031a5430080e4877f00d41df4b6783c600241398b6696d7078c1398b6a9a57064400f80fc9a5300e42f38d2798ce0f02692c08d1a472d8428e4d2189ae13ec65143c1875e135c1e04d1f83ce08c2689c3b11a253476234882e9a37078c1034cf983c613f467c4d1989f60f6266cc1e319da09f466c4d17820e021a68ac02b034a0222689c46907b52c3e0f18b0e9a2313f466e40af815e125a687c07318f1343626b84f70a35342e08980869a13135465a4ca78bf6329c28d4473994e17ea237c47308dd1a7e1da807708ea0f9209dc06102750f8e1da806d07c51a6602b85070d311a1e34f86869a0f0bc4238808c8bff1a742ff4d05849a137467a468f803e040a29fc53f0c52192434744ad8bae126c25646438d52190c19b438b871617641d44cdd83c6337267fc4690762142467f8d0385de337a34cc08d0ace162434c86289a03166c184450580ca14121e9c3b307a533fe66a83da99fb0f6467dc0e7197a198a67cc2ef040d33be1d9804919dd14162828cd5011933de02c8ce599ca0222046c1e3011933d6291852c898b1314263802499e709ac07e4cf187620bd46628cdf19ab33543334cef88620f42237c46f092d33b628083d88caf1a7c32b84e099d7162c2674ce980b2141234cc6490d3119de34f8677096d1a4e34e869287cf166c1f34c9b83c6015c046c5071935022e04580010119339e1d7802f078133962fd86490cd2325a671c1b116c92dc65b8865699c300bc2704cdf83c614241034b9b83c606741778b9b01153376138820499b709ac0814cd98cce335410245058762141423383da8d0b1a1431443df89fa0bbc1ef8b6119a5335e638866099ab19c4313425b84b610c406b4cd389a6)) (q (ReplayFast.packedGroup 6 0x50a5f3c45108f12f9622684ae97c70cbc66c4323870a0c8c1d342b587260ad25f0c67303a92f7e288819a97bb114422f4bdb82b631125ecc5870b7d2f5e2ef84aa97ab126425542b581e62ffa140c2b505012f4e079828e965b14441f14a718192072a52bc2090511295603b8c8c86430e1419083a68c2318143084063965a295c032806314a9295e5968a7100c2295a596c05500ae01645964b1180ae0fec284808916220f6a5e8c4e5156d2f3e56382d50c7d2f36029810d01092ad60d18ab50c2e022a5e5c06f18a52f2609e8c92978f1424102468f956e044c5ba462980e218a20cac06f0d1e0652003c089000e022a5e2c4fd1787136428d4bc180e634b25b8c02b1a2a2dc4699462b805e317213dc4fd0a3909de232819a84ab136401684fd00a617d42f9861d18aa075c0f886911a5e346c15e835f04ee09ec321862b04a92efe01584070ee92ef620784b0960313c4580466389ca198a5ddc13501b12db63208318965301241e74b2580522c72590c4d9156d2c7e278804f07a92c760438aad8bf22ab2587c4fb07fa00b4584c4d915e12c1e0148b50960b00bc0444b038052014c68b4b01809e0f4a578cca7010d2bbe13e8d2e95db31640694aeb88261a5a574c19901112b9e27b8ca282df01340b7469780921a5a572c503161d2b8e2818678958f0b545634abd8a0600a40838abc958f138c0f8463f8c7e0c62561c06f0cb12afe2818057021e2af613e8abb810e2de41024ab987ea146a55bc0330492182255ac03905a607c2559c06105de346a558c06509fa135c1f78ca2955f0a7c5b684b0955b1a0c2584a93807613943ba82d30cba17bc0f8473d89ca1824397cc6b0ee919963ae872f02ce1cf22f5c5ed08d217ac3324777806e1cce26c868a8e5b18740f846b585de09a2358c36b188919a621f851a8cc700ec3ba465f80ae345232cc50900ca315467982048cab14dc2b04629850e143c64046239a0e3512300c4fb194117b60318d12806300c4565452180be33b413a8cfa8487090c267446798ce12c204ac45d07a900c65a3803100be02541f48cc480632d04018806b18ed0bd626e80ab006a093405d86590ee903a622f816081cf0cf40e540e580c233e202dc50d18f100c604a8b430062016c1f48aed17862f4467f8bf5082a2fac11680a50146039459480e70a0e301c2d28c0881cf044402e8cdd01d2039c310800318e2138460282f50b46301a17ac2f5064e19a2072c093014a03945768bc317a208b407481cf064e063a02dc031045a025423383e90c02016c5718ae900c213f4258867b0c7a34741ed405b80b614846628bbe8a430ebc5e6866d0bda1482300c3e9082a18045718ae709ae335c57785a515e1180659c83af1796135c66b8bd30bdb16945ea44678062119c04a452180ba2fec3148bd288cf08b41f484670a422b8c28f8ae88a4317b41d78bcd0a3f147c64b446781260fa420a8467158e2b8c5758ae709fa135c6948ac319c60bb4634820688cf2ce41d78bcf08ce2f2a1d7c3af1a21119e27e805d09ae179c69482070cf60bb462a8d11163e338c581403180622d1a072c4f518f100c60188229012a0fa40728ae315ca018427e8cf905de189c333820707d2135c573841515d6344c57440e58062025459c822901ca119c1148bd709ae13f404983e90a3a335c33d8be30c7a325c63d8bd888cf13f402d80a507d233e41778c550cf614840b181a10bce119c1848bef08d61dda290c26917d1119e28e84d509ae2fb42d08bf081cb08a41f4841501ca2f645ed866d192e2f8c31e867b0d2a2f842d08be481cb13f4177846680632b2c04a83e900622ca458e80e5164a325c31e867b07d212c2072c22901260fa420a8c7b0a4100c604a80e50062106a12dcc970c7a19ec65f4141872e128c0ef403181ca00c404a8b470452024c05280a3013a0fa40a08bd9177613ec64b8cd50c7a0bb433d8191003e096c6698bde82830fa40a085ed99e22efa28fc63d0a3d050604980a5014602741f4872d02822fcc64b8cd50c7a0bb433d8191003e096c6698c008283024c05283e908ce0bb40a0819088cf017468d83af98aa147a0a0c0a3013a0fa400f825b02820bc45a08c970c7a19ec6698695181a302c2d08c0e828301741038d1b09a6189c5fb8667192d03961148095012602941f4841501ca2eec5ee8bd700ba135c0a0813d0322086e176820682832f7427e8b0481cb2d1c59c805d01ca2fa426b86a50102300a072c4fd00ba2cfc26b82691a521a941768191027a020458440318452025404980a507d22d0c0a0821b0bda00c430080e5177e2c845de40e583c6039423383af17cd18065598aad1562325c26b863d0cf632d2233c0ab00ba1cb40728be7006a1952018c3e9014a086c04980a3013a119c01881a70c022acc5568a93027a324466a4601821602ac3118bbf1602017c27d83d91952198c0e786008c4703945a045ed97b22eec0728aae88cf2fcc5e080e51569086e5fa8bc301ca2ada018c03115662ab402f850509f6325c2808cd5157e18f455d82ed0a1619ec0c8869519a6008c55e8ab902731494338403182161ad439986b10272017439680e5006204f40c882ed040e346c26a862517f2190422e865f063104e65df805f08ce13ec1ec8bc70c7a2f2433d85a10d2a2f12018c0ab00ba1cb40728b070062) (ReplayFast.packedGroup 6 0x1372319c4d709b2266c027895a8c5f13e428e44dd88560f42262c1a90111092e0e081c3098907be2618538817324cc05c894a810b01540cc80848173092c19f834f04ce02e40f784dc8bef045c3a141ef8922010c01f8461092a10dc0f7824d0fc502ee05581090175137605c885085fb24f41f7894685d7025c3a18117128107be01388450086010444786ed110a22740eb861b0cb634cc44c40b991020bac1258027067e0d3c133811309ba0bf402c80b905ea233432b826b050e2614284820511a218841f8861d13ba07bc027896685eb016426983fd09f62bc205cc113049a009c05585f705ea2774027896703de18642fe80b885eb044c1f882f48bef134c1fe84fb194e2c0a17ec0270bee044c12689fb0c6617d4310862f053e09ac343804d11d6195c4618d11179a25e40cc81a30a1e320448a82fd137d1a1e24a843713a210243a1844b0fbd18ce26984950382122c24881c318e218740f7830d1926274420487748bef044c24a850d1916104c21b824d08961d0a296caad1605137624a84350226093403e833f069e099c09b87428207070c0df828702050bae1a783470a5a0a3c135824b067e099c0e181bf05d617dc01386330d0e21140218041111e1bb444284dd053e1824379c61d0c5d1a1e126829f0c5e1a1c30e8d0503de1bcc027804310a91bce42f804112bd18ce24a88a110e609340218437012e1d0a175c34f068e14b4145828f04d6092c01382eb0dda1bcc26f86090c3218c414f834f068e32f414742eb869e0d1c296828b051e092c0e181bf05d617de08280fa85d7012c0e181c1192609ac01381bf05d61e3c2fb87cf049a0a7c31786330d0e17e4682808511ce065c0cc81a3122226ec44fc2fd19751f3e44783f10f9d17de0e181c1192617dc043478f84d622844f1824d145e102455742eb8386070464982eb0f1e022c2fbc5f50bee31c4318829f049a223c43d84dd177e22623c7c1c30382324c3c7821d113e068c0d488f2913f148c44689bb049a31ba3c7c8fb034608744e442eb80b20fa43e7878f05d6280a3e7c3e905d6224a3c7c24d053e18bc3438d0513a20bae28a82ea8de7009c24a848b09221bb4442896b02261bcc14f862f0c661a1c2fc8d0512be013446e87cf000e02141f480590f1d1f3e0e081bf032e068c0cc895d120a14fe17e818a8a5b14fc296892a8f1f0bac18646f389ea14544b0896700b2134c1fe8af08a5b14b429f894f0dda07bc30c86310e32070c0df8103116914b6296824b0a7e253c3768845110a137c01386090c3a19f444e84f70a36104444c452d910212541258043086e0cfc1a782670a7e253c29186ed0de6137c0f786190d1214b238cc27502120a7a379c1c3037e1f3c13a809701f222da29fc94f092a070c0e08c93086e092c19f834f04ce14fc12681bd0f1d14fe291804103860704649888f108a137429f8887113a13dc654453f84e6140c02b853f04091bb63768cc5113d1bb6124824d12d11b5e36b827504e2263236bc4950916124445c82730ce9195e0e181bf0205092e19f834f04ce12540e081c3049626b444586d712b609443768657086d1bb64ad82510dd91b5e24a81c1037a070c0f28c93004a10dc36b44bf92ea09c445f424b897e12540e081c30de6092c126888503ca324c01284370e3123460e181bf02060cb41358105157521be5bc80868de70cfc1a782670ccd1bbe1ba839e8ddb07040e186ed0dde0092333c1c103861bc437980248caf0ecc3788024897f0cfc1a782670382070c44f84bf004a07944b482490de112fe19f834f04ce335c4c4889f038606fc1d983b513c227fc01a850900ca12fc4b4824909ca18243338614897f12fc0ff86571459199e62a8cdd040a336c468465793120ed44ff80650a120ecc4f083ef09ae195c437866707b121be0328509038606fc31386831a22081455c88d104d6285409380f88caf0ecc4f083b513fe0fbc4c48065006a21bc119811305ba021c51e86570be9335e24a81c10386079c01283b3076a10dc66b889f13c227fc01a8cf312d2087c4378a2d0226102402c84fb19f3135c5784cf384921bba66bc495076610dc66b824b0ddd1a2e34581d699e3187433e851899af0ed41d98cd7049a1bba66bc88f1126221426e821f108a2274017840909f619a2662c24b110932f6082832c9953070c0e08c93111e009c020804b108a21ec204851b0d0617e465181a3043a2232651c1c3037e022c5e6810501f621e2648c209064a08ca297c52f0a66133a0c4c4a10b36062423d4c7b8306061c01242e185c2303263bc38f02f207620bdc4a102f6077262cc38f030a0762629c2a904120a32607c09f057204da606c4ef03fd0a462c985ae851b0a441a2828c9817054c0e34c0186d630022ebc5d70b9f15242e74c0982a611822e7c3950b9d301e62585be980b032c0e34387828e115c0a142a5870e0a921d3c331074d300e1c185c0980305440e6432f85fa01d463f4281865e0a0231cc5e30c720bda191c5dd064512b622284ac8753082414543a786ce0e9a155c38705560ea25fec49b0baa12aa5fdc1ff17f313bc2d64bf78ba6152464a45318a6a14c42674bf586ee16fa5f9c1f305c52fc62be816306112fbe107830297cb176c5f2415582aa118a5f6cc47188a011405f814700492fae27683d094e30db45384be988aa))) (q (q (ReplayFast.packedGroup 6 0x252c00585510c120bac4d8899b12de22f44d4888b08122af2175c2eb0c46234c46688b90ea622fa311c6190be617e462a86830c361a445718a2e8c3726144c68d0d12e91826209842a85d7252c1f4842b108a04c64ee8407143d002e03e801500f20d1c039834f051202e4098860900162264509840d143d002e039807700f20144175889d123a23344c287df00150bae03c807305d6006c4a5852509d6007428684cf00e601dc03c80510c3622e4458887909fa00a404385f30bf231543418cc70a36236426a856911ad186e03c86190be63154688892e8c332c0c4404609802a01cc03c80770036252c4b788bd1352222c48589a309fa00a42078abf160626c42fa85f30bf214942868c7118aa1a0c6a28cc7133626dc3388d47136510ae215853c8bfb25f413888c68bd70ecc4b2841103ce12540e0848b0922070c02684e5004a0c3403a84fb120a067c2f540ab885e15b2005c029160602ac00585f28bef0124216856c89cb07040e181e700f2009225ac4e500762dd430441e380ae021a0b5c5030802188a005c1e30bfe3154102820101c612d40b5800a8aaf103c27e8b0889bb01cc32b44338e3233e44ea433f989e0e7a17fc13701fd0bf64d483fd133d0bae36b874a853f12040b3891884b72c84379829e8177067c2348b108173005449988810212044c45a806710a1005605c80150aae255a04ec4e90086106426e403585fa24e200ac03514260bfc00a81e70dd600d44ea84d7112e12542198933069e070419f81c3043e098405d8b43156e187433e82eb004a0ed44f9809987de13ec65f4035892a0bfc00a81e70dd610cc499834f03820cfc0de81c31102045c10f8261006a0ed40128097013a1d6412d840101321cd212dc967049217da01ac25b13ba259c4fd80350492139430483eb0e5d096e24a848b0922096c2fe8d450c46197427d85ef16420c322fec9d112be13ec3998b2084b70fd420089d08177225c1248b42813321a444740158132096c04c832d013224cc17f86bf067e0d3c1308015017612fc0518bc0897f125424584911126092418640bb812e199a04cc0150d7e250417f893301321bec38a803304921f7c59086190c3617f432d80bb1a8a12fa05dc0bb1186010c1258d368fbf233413889848e2b256413888b68df70d1c1a78289037a1b3c37d470d92b234444b346fb928224cc04c8117068e0d3c144801505fe07040e188670df51bae0e081c30766010c0124099868e0d3c144801512820bfc4998893110e21e40888271076a07040e180990496009464580a30d79026604b874a802b250417f8933069e07041a381c3002a1bac1448099110e21e408882710df21bee3a58097004902661a786eb092a005419f86bf04c2250417f89330df61c34219871510be09243ef80990bed217e08b89591a8222dc28480ab04e233f238ac1c103861c54012470d8df6045c0e081c30086009438780a30d811bae00a833f069e1afc130894105fe24cc24a88810e1a10cc37583f507d62772375c1170dd6027404b87588dd707040e186eb00491c360e081c30086009437d86eb8dd6028c19646eb8dd6092449546fb87ea0fcc50f425b869e0d1c42f401592820ecc00a888f110e0fac284825b1139005637d833f069e1afc1308495076610cc00a894105fe24cc0e181bf01f6199c38688698492257a386c3eb0e191bee1a783b3128224cc1a3828910d21bec439898512ea13ec1fa862290e7142413888bf07d6188c4664869910e21e413886fa8d7f25040e181c11926125421981e505fe01040128867126622040e181c103ca01040128c931272045c1f586bf0e1b028c3864867876a24f2431c08716f22b9217fc2ff128d217e145865690ab0c741734847805a00a4442463180960b8217fc0b90c62154417f4845882210244ec42ff8c620bfc1f489330382070c38c8c9310be211442a8867049200cc59083f50c32218c2fe8bc10176211a42fc89905fd18c617f81c1038621a43188c930e331c64204840f13a91c66433840110bd18c643482ff1266070c0df8899108a21cc42a886704922c8408b86190c621c6414f884704d604dc07c48998822103c507486985fe0fa4499886911e610441fe889910b6232624a848b09220c344648a0291e721a4499884510e62154464c4f709b233c4590486985fe07040e18c931192217c20288689193070c0e08c93017210242ab89ee90f7289468689d890eb014c464485b990608ba42bc9d10fc6257a425c4fb16a11f8e02c8b0e8f1f021c02c893c85ff0bfc4a1474380ca1aa229fc0ab0212148217fc9330382070c17f853f108a217c649874310a914fe49c8933038206f40e18c930a7e221426c802d096219f4341861d0bf207c465182cb032e067c0d2887f10f601340ae453f8e86044c0e181c119262ab401481c1037e001c04381970352067c02b895d120a14fc4ac4743964218743e742ff92660bfc233c467005e0f0217fc743108a216c3c784f509ee13e427e887310ea215c17f8c810c520874135884710aa04241248aae8f1f00d426b86688e87135c3c7851d0cfa1a0c63885f90e860efc422478f8f1e1f3e33e84b08f1f13f427d81c1038631c430e864909621a0c2fc8743108a218c42b884b17a2079c42a804b076a00923a1c02f0352001c65146ed83ca079c116468789d2) (ReplayFast.packedGroup 6 0x14942b484e718e507b60df81050232043c64e88bc833304e40068199020a04640878c888333002c09c8045018e0664043808b00ae237c0d289808333002c09c80470092004c06380030bf21a0c0cc81ed00ae155a0f6c5f90d0617d463883b5129625d430d85250a1a138465f899109f2139c4ca8569099d06664af895909ae09ea09cc0c700060ed4005894b0382070c2728139086206640f68287010e17d42f98c7118aa14fc2f4895f12ea0794348802500e612fa143c1c10386014402b802503ca25620f6c003076a139403e81ed045d06664a581bd0386041408c80d30a5a31ac29f413980060ed4272800b00fa252c0de81c301b6097c11740c780060ed4005807d129606f40e18027005e00b401582fd09ca0464062843101b6091412f8959075e2abc25f826b09b903164af88e709d6097c0ff82db0465000e005807d1296000c09c80c5004e00bc016802b05fe066421d80c7086224e2063c1bd0386036c12f80c712bd06664a581bd038601ec18680db04be257c46e84e907aa11744b285eb12da1c345b08694818b252c0de81c3018a0664143810501aa02ac06983c1048a097c32e83b116850a1e0cc80c510960a1a1e0c3c100f50a1e4a581bd038627cc21780ab024a036c461824504be014c4b080870c2e075a0ccc119033217d43c7419998e206642f48938833310ec03e894b018f108467740c5929600340248045008e03142f280c7033231c41e089d100f6257c08c87e2818b011c022800d048a03140cc861d03ae24aa0ccc287038206fc2fa8661010e02240868197127a13ec1ed8465065a0634456819911610a1e0e181bf00b2015c029897911860a1c07c45e5808e011402481bd037e036408285e50bea021c045805900ae01540cb89d111d625844bc891509ae2ad444f89be8bcb215c638884b11d619244fb4139929606f40e1899f00b204e417e80870bea17e4638861d0d0614b429f80db0c6632d229fc42f0862268c2f4899a8a5b252c122825f03ae256a17ec1bd03860bf209cc059129606f40e181050272009c01780d50862266a09cc105129606f40e1813901aa02ac06984311346091412f899b0bd2256c32e83b18bde075a09cc049133618cc27d866f0ee9000e005894b0006041409c899f136201641d88521837a070c06a853701a50ec63198ae6827304144a5849509161244086811902720ec433a8a170156003419643b189f6252c0de83b100f615b406c80270092011c122895f09b21a2a1d8c4fb00b232846864139929606f450189f3085e02ac2fb80d9004e011c4e8824512c234342f281d68007002c09c81e70762000c4258a0309ee14846938d0c8a43252c0e081c313a20ecc024802505fe0144584430d80f606f40e184bf01aa036c09282e184be2d0a03dc42f08622752001c1e7129607040e18001004e000c017802d005614b417f8521097e01c401283b310ae239c12f82e100f6279a17fc495037a122c24881c3061a0bfc4e8452d837a070c4f182ff12d512fe0de81c3117e0bfc45b43b18016252c0de81c30c460bf601383b08427049419641398016252c0de81c30272015c27e8213133e26c428088bd05fa2d441d8c02f005a266c4ad82ff8862097c06d42fd80ae003401388d0842704e44a784fd00ae2d9a09cc00b00fa252c4bc898d00b21f8c4ac84eb04be011c11981ff05ba264403dc4d515cd002e4a5801501720144005807b00e201bc09c821305fa0bfc4438979120e00a427d80870be618f42f6898085ff005403d80710272252c005821305fa01bc02880b909fa0bfc014888b112621fc1d888a10e862e6c26a888d0b46229217fc4fd002a014405c80870be6315469782ff04e62d444cf42ff89fa02e45a88a0285fb005402880b9135222744c28a2f0052218a109c2fd0cae084c4fd41399296149400a807b00de01c400580510172154425f852d02720bfc135865701720054028800b00f601c403781390a7e227444383b109f634bc2b48c55114a19ec6a3453f802a014405c8029010e17cc62a801500f601c402889471a5e24ba296c01500f601c400d801d00fa252c26784eb045d12fe4a585510a1612fc4fd889312f224544f98a090052103c4378cc6897f0ec401484bf0cae261448e866d146d12fe1fe8b1c8763227443f888711520ff433642ff80f6252c2a8807d037e0bfa09cc9fb112627cc014840f163901ee005894b027201ec4fd88c3112614b4109c40f13e60fa4204842b13a101ee00a8051017201ec1fe84fb160e13ec1fe887919a2186203dc01500a202e44d4889d119a00a432b80870be6315403d891d00ea2614284867880f7252c4d488cd113a005432b853f145e149405c80510052021c2f9863d027213ac005801d00fa058c1d8807b146e143c639821304d6162c2a642138cae014401480870be617fc69841398016005402880b91296211c17e80870bea187409c89fb133e12fc0eb8960827302e4423894b00160bf4425801500fa08bc109807501720144423894b00160bf404385f30c7a17d430e801b1352259c44e88cd123a2f44347853f076227742718a2f146e04e451942fd85fa195c4fd8893081e27cc2a888c88caf0ff41fd8a1e8c470bf44cf89a9136213dc5a8400b802a01f403c800b045d104e209868685d726a4204899a80170054039807900a2)) (q (ReplayFast.packedGroup 6 0xdc418a839e830f061c0ed45bd843e0a2213cc2790b7915de2be853b0b8503762bb81fb05d1031e06e8541018d19c6033806f0369155e2ab86ae8cdf0bac33981d28cdb0a743f3466783d60b02332c1771a75198e2e98c948cc305c45f44335856207cc11642f988a2064a13cc33504f20be2324c0f70c91197e070837f03a919760ef80ad0bd1196e0a581570049173662783a0869f04c42ca85cc84870d2c19e834f0485195e1a5833d05c9192607a80248c671de440d81670f6918be10483048c470a8413142c18582009230dc0490845090e632824306a918661ba83710f69185e14d829d0fa517f61b983710fe517ee08a8a9c85870b0c1aa45f781c207522f7c16d03a117ae19f83aa8bd307740ef85e580de03f22e6c4a3072e04c40ee81df0b2601bc695456d803e06422b4c4231a6a106a141c29b0505155e2f8839e8a7f0dd40ea452d86da034413345218a920a8c2af450186d62f6a273c0b50395139615484dd0abd13862c78599099d07f61b482a303fa08ec13144dd8a86151c26744c5809e2bb2125c2a9049501ee1fa807a897f13f466944b580ae1312253c3f515cd1256202826889230fbc69042fd8af20bf2109c2a30425122e26a862e88d3114460440078052001a21fc4110cbd10ce02b8aee885f017466e432d85420cb2209c37d17b10f060328bc6865f101c6704039807213820d8c1b1065d0ec61b381c8818b13ac062409389da024a1d7c04f19650d1e1c1860b0d4e0bac0e9857d02c611ea196c3950a9608341d1430d893a12aa180c53d19de098217fcc45039602b463e42fd857e056c42a42eb870616fa170c20919590a7e24d83910b99097e22284a684ab0db45f6424b841608b2109c20d0a8e0e8a0f6c0cb1815070e2a485d301b906660ea8611023d05560b381d282730e3452b413189460e5c2e6410d890a15e40aa410382f20e3c18140d9872a15242e540c7872e128c06e85cd0a8a33aa062c04704be07fa05cc02f087d02ae02b8d2e812b31c43314093809a0252042c069027a06bc0c840538382070c029407b80ca2b9a016cd230409007617782068007000c428802d1296021404783e900f60054125801d19de322c04989f713e60ffc4e84093812627641f989d481270fb41f58a0e810b00b403d808f01460212016c94b00f600b42908014805b024c4a5834f09160d1c24880ab002a02e4036806b00ce01a41448479018a031c4d4899f1216269401684690eb9031e055801501720d1c035834f00ce0a24062806d091612440348479129606fc3ef802d018e024433240c7920e09c4458402d806a027401683f5081627da062c06d091612440348479037e1d243a6873901220a7c39540ab80f614844a540858382070c3878711004901ee006803d002901e60328500805b17f44d1401d825202aa005c01d1931000e03e894b0016000c1f48cef05d601e41fe840f08121c6403d89d1005a0034023885a805b0ed44a581bd0386139405580db12ea0494122825f09fa22fc4af8679005a315c0eb40798006002c4a583e919de04c2029c1e5008e0092001c947001601f44a581bd0386000c1da80c700a6009c017802d0056139403d80c501b607b41704053818e000c005894b00a601e4042813912960ed427280490aa22752042c00b0006031c0298079076a03642728049008a011c4cd8085020a043419688be81b3002c00180c700a601e44a581c10386036464981ed1686285c4d1897d09b2066206cc9750206015c4cd88bf021a036404341ed89d22baa06cc99b0dae07b203cc94b00f602d40de81c3001a014403c807301b615b4109825f020a104c4af808712ea095445f4053818e000c005894b037a070c1dd80d900a600340288073042610bc2a880ab01b60414122825f010e12d44ad871503d9084e4d182fd12f9014e06c80c71296014c09cc55112fa015c09c84fd0426234417ec8c7021a21bc3484139929615444d1405381b2135c1dd80c700060ed4005807d00a625bc4d1805702720a1e023822e8273252c21781c1037a070c055802501b604140f28245096a256a029c1030dae04e402981ed021a021a0f6c5f30bf231543418d2f0c3504e645c81390333015c354410380fa037c1968139020a049427b897d00ae10ca06cc0c700060ed4005807909ca01140cc81051266043406c832d1159036606c8079021a04e427b8d0281b30ed42728047008a01e408181ed01b2268c08688c681b304144a581bd085e0364122828700a604345b889a4850f1cf445b41ed91c6043445641998016000c1da84e5008a135c063894b087e06644778d0d0aa223ea0ccc003076a1394005804709ae10fc03c80c700fa252c0de81990bea31c430e83c10c9207b408182131686075c1228bba842715444a541ed877621ea0ccc4d7087e01e4043808b00a6069443a81031a1a04e624a848b092219d41098a16818f000c00580c7027200340248045008e06640f682870206021426b843f096102160df895f11ce13644f184f70a3619f4341861d0bf200dc04580851376065c44f8910850f003402481ed008e01141da894b05fa257c47388bf09b2014c04385f50bf2187434181f10a360b5c27c84f713ce27ac14389e285fb00340f685e9037e197463885fb0cfa021c0458cbf00a601540cb84f9116223641808cba850f) (q (ReplayFast.packedGroup 6 0x15ac26d84eb09de244c49083bd1249044648d8489091e15f4178850508f6080c48b827300b6248a074c0611566331c1028ae51396273c135889e8153087c4984039843e12c433e8c71015213d427e8039113502a610f8225044e22944548c550b6a16cc08880a91a360bb407180e907bb14441ecc4750b3d03a631e8c5515ca346c176820504d616d42d980e90b3e142c64b8a0481d316dc2d9846507b61d1a071c227126e229462a808d12a902a6088821f114a18f405483d912f502a610f822712e6044411288a5115212c43408c8f0cfa31c42ff804106920d340f28567060a00e405488e101c625dc20a8a5508ca260c0d3848281c734a44c140a98a1a263c1da8069010a06bc63f8c7b07ba073c05480a7020a03ac45d827501c500e610f83b5008216dc2da848f03ca136c267897709de07ec4c9803911c206bc09e80e88acf0ed42db849306a612240f285110ad6136c27584ef12ee262c1de89928223044404085668e8f227c5024567843e05ea088c21f022205ee49f80651261044610f8227022205ec4984417844e0ed42db85b503ca14345fc84ce82f724dc1788954824f01a4093841701fe029c0bd8a5482230d341a4821f044e0c1411288a5115231542db83510b66159c14481110e8e3444139869311a91d1e2db85b3117609d4349898e8223080c3f888bb082e028c4bf81110e8d159e10f88a518aa159c10189308acf087c1128227114a22a42db85b304d6159c4cb827314861a4e286854c8acf087c498821f044a089c45288a904e609ac1a68349060a01a434988ad014a028c1da85b70b6a16cc0f280fd0ada11941ee8589099e15342b384ef148122b610f8227069a0d241828814915331541a4834d12e2266427e88a9060a26e4178808d19be2684634899d082a2052454c4b10cfa31c431e85b709260d4c24481e5192e26841da85110ad6136c27584ef133a26bc1de89b4914b19ec450c4b11291227e285854c89b716dc2da81e5076613c426743bd89b60ef244ec26b0a99226e27d84fd12f52266511809d1421225e4c189a71a22232a449c9fd13be0fc4436488f89ae13544f4488d808208b2445c4d30d09017e02f8d1889db13b4628450f8a1e08ba016c4fd00591e8604f87a088e311c466f488780ce029a425c0291a1514262848c868d170ddc60386668cc30af4425461f872a172a18ec31d0d1517be19985b0866b0cac19a432586f617ba0b9c32502e505260a4866085fb0dac17e42c980ca187a0e0c1c10591221637587370f5329fc2008a8c8f470ce4183465786ea0552049c0930cad145628a84ce868701241e842e586860ce4172472b881230da375c6eb18760fc462046eb87fa102461a466786ba1baa2fdc72b193d0bd64fc889b10d6288c17a8a208227044c2fd465b86d6199c17382e503ca196a3d0c2b902691e3e0f28d1e8d7b0f4400984ce8d771e3c35e82970d751e3e14e829b0dcd1cee15f8391060507be25c81ee8e6f30f462183fd1511043e39b810f154a041c532410f8216043c523473795ae2a3c08a8a48822f1cdc39d4113822e2a940898a64822f045c08c8a468bf72dbc2fd8a5c85830dac0de8c6505820d5239dc7a30f520a6439d47398196072a39bc7390f420a6c39b4739852e0a7439c42f58052044c17a474d852e30522b6c0170ad915c62b8878e868f11441a3431f86ce0c7a319c74d0c6521fe19382091a7a04e243dc4eb03fd037619580dc8ceb07d433a414f819a053c0e64719801e1c6243cc00f001a03ea43ac02101f51f7e19981b88cdf053c337417382e61f7a329c653082521ce0b682fa8d37019c0dc419981c206622fbc3810bed19be06781c685c30b1417042f78b1a165c298426d84da0bda2b5c5110ad518b611c835f0bc514b629b852c856f0adc34d42e1864e0b82168c38d04120e0c170866f0609094e31685e305a2094a3a6c74d0f0121be0fb826489e715d42794869866608ca07cc021003603e200fc01f003203f22f5c3830bd5219e163830485b30af416c4863854208241c683a28e870ddc3a1485f882e029a42dca9f16fe045c5b448578b5e34e42d842c98b6a0b241aa485589423322428c03d01a9212e0b482fa903b0dc41bb881c908f15f4193830486fb08b41be8232874b0adc1c5431f863e0e9240dc81b0271211615b8be290370d2c17047e3856e0c7c66c41318ba604c23efc2c505c10df60208c0c85f70df42c382fb0825114e163857108a512363a4848d075913ce1e484f28f970dc41cf478f8aea133a3aec38303a507561c181d48eb30c543c047538ade16b22dcc2410182258a123c2470b711d360b481650f951d2e29d80df05191d261e284608e87155c2e0473d98060e0c5f0473580ce3272399c20d05191cbe0c2818100490b0e2da82c28e57011402382e88e33003407e471586b60e82386c79b0a0220fa33cc38f0cf11bce19b85f68c2f185c37987f6866f184c19b46fb845a08d40358c808237184408d46f385360a643ee46eb86ee0e8231bc315073509e61bc86a70c6e09e4321436587120d9236bc5450b95188e11d86228d7f0e0c15f83050d2219be2be81630cdd1aa624380bf01651a4615f8302831701a40c5468f807a029a345c2bf0b2a0c12343c0690321086603582188cf306145f741318b2a04c20fec53503f919d606682608ce7) (ReplayFast.packedGroup 6 0x10c44fa8895081e04545924027800e24dc01c823309e20ecc2db849306a612240f2856b00fe262c5db8a2300ae10446574007926e00e411980050096136c286848909e207941d985b709260d4c2b5807709a613d400380271261001e26984db09ea265c5218a2b00ae10440d48cd3005a1a0c13e85f911b610fc003808b11fe0154455404b89a624dc01c823309b613d4002897b004e282c2858a05009619ec3418c550bf210cc462806f13f210440d4843f000e022c476889500ab041412b80ad0989012e26d84f50221009e3428c9a803b104425a4005807202a4002885d12e62714487805709fa00744e7804b00aa26f465f86830bf2009c0cf89c280ab00e442e89c50096015c2db849306a612240f283b309e215ac4e08601007221744e2804b09fa01944e6805504b2334c4e3406589fa351a02ac48903ca0ecc2db849306a613c42b589c10c62239401580bb1385012e20483fd137a270428884da803b00e4002885d12e6015c48789c5198e189c62a85f90cf6007402584111385012e24589cd0c6223940158ae8803b02a400289c512e6243c6638c550cf613f412c8111138d00160548039000a007402a8987123e015c2838c9b033a189c2fc806513be00bc04483e911261a74165804b056230340ff8a35097209dc346404b801a012c47b83e1027501964c3819d05620ebc165869c80ab02a400284f9003a0ac402a84b10a32103c20483fd09a6019404c89d70aba27c204cc3af05961a740ce80e280cb25fc4bb897b0c12262a02ac67b0d021a0c62a86410bf2326c484805505e6067418c802705960ebc4bb406393f2276c513850d09b5007601c886d10b2213c6638c550cf6189432382f109fa00e428c84b30b1211ac4354005815200e4002801d10da2164427887709fa03942888c5509b619ec43085e710d500761da85b709260d4c24481e5003a261c484899700aa0674288856b09b613bc4bb8993004e260c03185f4803b015c00e84f50a2228e449380e5033a189c62a85f90cf603a42088a2a804f1024582401d80ae0ed42db85b503ca136c26784d109de009c03284fd00ae007428e8913124a246c031867c80cb009c48f89df146a067401780890bea2884031cc71065d009e01389df080e2882013c4110812276a002c34d06920c0c01c802709b601940318099000a21b442c86b510c1001604c8005024d02662da85b3123e249c48b89131136167c23283db199a0262002c2ef033a00140f080e513f900162da85b30c4a189c30385f9000a0224232802f0b3e27b2093c987121225ec4bb819d09ae18aa013c03900c602a427a8027130e2164484897b07fa080c09385f2840706741fe800701122224015825711c218c44c98d470cf6049e31e85ed1305009e27a803900c602a4013850b147221dc4938a0b07fa03940ce862718aa17e433d80e9800e02246a388ab0056291412b863111fd009e27a803900c602a428b802705de213c48f891707fa180407440e38352246a013c4f51a36315433d802701c50446269851881c713d401c89fd01c6351c50685a1140d038e432841113f1009e27a8d1b18aa19ec31385f90c4a190425c803901d20ac4013811110da0fe40714111807206741fe831911260b2c1d74027807212c4436819d06320224165802703fd03a6427891f07fa351c49485a11249038e51083fd10d502a601c823280cb019443589f907e2276a032c06510c20fec4e9406587da101c4324039843e0894113803907d2252405480e9165a0d341a4830307d201041a885b5091216cc247889b08f2038c2cf84f107a2142c145811100ca26844bd8917140a27e41778273081627d422287f280cb0fe41fa89831132222c032411193860fe44e0406580ca07844868ae5124503a605489490072089c10f811111360fa407180e913f22c044e0897b122e282c235813b11da11742d64111815200e41f48489091e11ec66040a9822200e41f480a90d3e0ed44a48227044a087c2db85b503ca16b427784cf09ea143409384051275049e4c189a7138628ac51389db05e209cc26b8685040504461a882250152136c286803907d2010427883d108fe089c34f8341024e027434b82670221049e32a8111973207fa054c225043e089c01c89490152038c26d8489091e165c23b40a98152226c071893f01d30fe41fa8983138628ac44c806511160232054c0e30152136a071c0e307de0fe44ed40e393f210144e940a987d201041a88341091e12e405489f9080a102c2cc89d313ea0214580809d0d2e118c133857903fd02a61fc8944807300e407180a913f9038e01c88a518aa087c4c38225135618f42d980650782337c2848ae504d60bb40718465199e28c2054c039114a315411389c5043e261c11289ab0152247c2da85b301d2233c138805d085e080404684f505da0f6451c40e9843e0894113803913560ed44528c55138a261c054891f008216dc1a8849306a612241a481e501d20a2c51881270a0609cc101811105e215ac51c411189d61582074c081082d02a62db85b300c22acc1778ae509ea080444e8a308073229462a8227044a087c2db83490b660d3445484b10cfa31c401c8303015213f468880e90b6a12242d9848f121e22cc0338111124e081448b847900ca167c572850b124508162db849306a612240f283b50a22))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6094868e8133042404c40ab807e01a40d780a680cb0c5c03240a98506313c2fb40998492096a029c0290186330a00ac02900a60052046c0111971022e14e8714810f08ec043408986b20c5c1cf408787262f4a01ac4a1006902061c1815480ff0e0c379402980521c9203cc0df0e7900d6079803480df0dcc1d040658cae313c377406386fe066202cc35d0ce5015e1c8831c80ab15ec2d8401d803a308a027c6eb007b0fec01e404b87da0fe4540403d880e2e1a01ccb8b172a0fc453340358726077a014c029196e1c42014c3b5076600a401e8035007100f61da893f07de252201cc039007a0ed4003403d876e0ee42528496807300a41da8b9d07da2eb2014c029076a0ecc5c383f5171900be1ff83ed150500ae15f836917e500a601580290766129449d893918c100ae1d98b8880530ecc5c8400b801603f2013c03d0c350076615846d165d00261b382aa800f001c5d48b9f07ea2e52003c00717420fe45c9400788160fcc5cb4005800a001c1f48ccb004d001e004800708ce2522004c93b001200140f2801c804f002449f401d89e224fc2db85b5076a1452004c03910a625241fe84b107fa13ec02c8ca0800b24c400280078072214a002c949000e315433d800507fa2282002c00718aa19ec31385f90c4231c44a484fd000a16d4013801d077613c401482dd0af611742d3802b1422018c2078008805710fc48040298a322ef40144027804e007600e85a7009627c2013c02709a612c41f484110856288a00ec4fd111e1462003c057129200141118007082210241fe801c8053134c26a8a3f14361824503401d934e2b9403140079292001400380290b4e27c4017801c805325240038029009e015c00282231292001c49a86830bf2212c33d863d15ca344427e8d1b05da02ac13589e5118222440568055198e244c037806513a6142432c8465020a338c043802b11d101962db85b30d2501564f285b70b66227c4f6404f9292001c014867d18e2223c6734029911e09ea00ec4d70eea319c13d4007800a088c49a8057129213f40028ae5000e007450c811900520b7416d8a4111fa1354015851b08e6078a014c05715ca344446a84f1076613f468d85b709260d4c24481e5009e290c2b58a05155a212c04588a3018a28ec25f867b0c7a14240b4892300de00a2027c05715ca344446a84db0afa331c28b892300e600a44518aad109500a602b80c5015a28ec64984bf027a1a0c47e85f90056021a00ec9490962252400284fd00ae346c688800709b6142c01480ab04d62ab40278cc705da19ec31e8509003a11944a480050446246c44b8223007212241a4806f032a338c02a81050cba044a02ac087005623d2027c05710960bb446d8a1d11560464043808b0056065c47f82db018a2edc25f867b0c7a14242328169124e01bc5b2402989b6142c2868d11118a282c4fa8cc70232245c556806f00ae212c0438895005602b45e488ec800f015c57289491a22136c055826b09fa228433d86830bf2212c003850d0a1600a44628a0b112a331c09280ad0bca245a014c4db129213f4688805715ca228433d86830bf2212c003850b0a1a18f468d82ed000a00e42a8801d1a2228ac17a88cb198e04940568ac312350076284846509fa17b421f8ce9124e23fc46d806f19c5001e31e84f111aa228c5758125015a289c50286590bda01bc4914005929224dc0028039000e007442c886109fa135c01480010a3200e426b867d18e221ac2028774805300e4558886509fa16d42d980290cf631540468d1b10ee0bb41ee402989ae009e27e8518803b001c00e8059092224ea00ec007126e00140f2801d12ee015c0138caf0822276a013c9d30b6a16cc4f6802708ea144434f84d10b3e0fa410d401d926e001426b8409003a00a40258c710cfa147413d889b0102265a025c4d70812339a014c40909ae13e428e867d0cf631c462a8c9b13260cbc4c1401d89de102426b85b70b6a079400e83b5099e13d405c851c803b102426b802f12f609ec34185f9003a27e2013c5b709260d4c24489ed13a60ed42b54007926e00e41198007004e0194002804b027a0ff40278055005201e426a8a29155a12d203cc02907fa09ec62e8683032e06a42fc82c9160601bc4654065809611740444055807208cc02a84db09a613544538a3f04ae10c40f74055926e00e41198007004e012c02783fd1949013e1fe805909b6260c0d4804f0052222412b83af0c62264c26a86950cf61a0c31e85f919d2022c4cb81050a16263c67684a7117625fc21685fa809f260c0d4806518ba096426a86311325012e1fe80590096260c4708aad1a29012e03f83fd00b20f5c26d8039009e108467283fd0056012c47a88f119de141447c88ff09a6142c03d88fc809f01fc1fe84db009e0154015804b11ea04ac12b842d0a0a327c47f88af0a1601e447e408987ae13c4027803907aa2c04221842080ff06a40d188f480cb260c4c581a909a6317202ac3fd19ed012e014802b10f9009e003803910b200e443583f90a3d001e27883b3007208cc49b85b709260d4c24481e5000e2164432856b10ee0bc4013886b0b5a136c27a8039056215641d7863110e20b2c4268111034e2db43404027891213c40f283b30b6e124c1a9856b0b5d001e26d80390466001c013897b1402015c12c81ef0ab6) (ReplayFast.packedGroup 6 0x48423086030c0a121430586510956041c370875d0e15041e333872881771c4c3458704816f13f41f483c5016e31a413440b796f62cfc3bb8af8816b079c009801b038a06bc22e8a9b154e2aa40538aa109fa0fa4634849480ff079c009801b03ca0d0449689311292311426c84fd035e029c1f4820718d205ec20a893a80970c9c0058105002607a400d81eb03ca00845558951170a254c5a680d30066096c03f8b7700960d540e28aff05a61ba414e86fc8097079c5b1838f071a03e40258ade80ff00840098327003604140058aab01a6254c0f38b6303ca2d345c2895103d207ac17682a900fe0e3c081878f17620d5405384fd038a0fa43bb8afe80ff079c5b181e5169a03e456f805d1762136427e8b2b0a3101ee36f80e10de9012e35d82710ded00ce0de804a801701ec37c807f001601ec019810503ca0a6405b8141020e02d407086e2816b02d402b8acf045202ea083c141072202d40f3801b004607ac182830315a2167408380e1031a297c17f86cc816f006c01080fc80ff01ec00580b5020a01fc0e780f9016e0ce408480e1064e2b42084c1cb0d9d02de03d810500fe073c07c803300160c9c56880e1021202dc367410983ca0d5c127892d1256319203fc07b0066002c05a8105004201fc37181bf0bd2122463283570db202de05a8c6d0e120a7439381e703d60ddc1cd864b0d4e211c2df407f86720e3c0e586cc80f70aa41c68033001602d40f381e903ca02dc1458551064e216a02bcacb04a22b6a019c3270016041402786e700660e3c36e80f901c22b42019c1e700162d4c0f28b3d03d60bb418283030066185430e8c550cfa337c5be869f07d22f145c140338066075c5c1404f85521bb2005c00b0de100b60d08a6680170c3c05a801303d2008c0f581e5009e015c005807f0212042c128892d06aa00b42218439078a01ec0af86c90e622bca085c0b5002607a401181eb129a0d54016844308720f1403d815f0d922bf40d38baa82130414009801b014e1e3a05bc0b7169209245b940b784a2093459d407f925609444a5407b8026008c5b5402d8daa1b2c1b583670dfe0c5c383400b85da013c016807b020a004c00d80a7061e132c26384c1099a079401086ed0552154c2ac80b700fe002c56540b7820a006c01080fd15b101fe1f480b7020a1364084867d18e218741df81f1158e00dc165807e8213146c27b8bb880ff132c26080130046133429c807f02c215ec57f407f803600841e280fd15a501ee027830f00ae079c0f5830300fe045421d8305016a131c00d81e514b2296c089855314da29a426c807b07ce298a03fc30f0f1e02dc08280130036029c1f4830f03ce006c01181e50dda156c5ac8b431742136427e866917120b2420a8b92805b0c3c05a81050026006c0f280df02160424083807f0a4e043c053802d0dda156c5a1410f94ba02ee2ad810e80ff079c009801b03ca01fc1288b3914b22d0c02e80a708322d1c5a28495167d01fe0f38013003629ac5af8ba3014e017420c8baf175612545c74057820a015c0858109020e079c009801b03ca01fc59d8b3914b22d0c053855b0aaa2d1c1f48b49024a2d2a03fc25103ce004c00d81e5005a029c118402d83ce0fa4376807f16be2ebc5d184d9005a15545d9407f8ab6154c5ac8ba101762e9202bc38f071a03e40f38013003607945658acd04a2092456d8acf0ab6154c3c78ad915ae2b7405384d902d601ec569841515a9013e18781e703d6040c02786cd00fe015c348873b195a0e1436d86cf01521b4a02bc1e703d6040c36681e500ae0b8c0d7823080af079c19c86bf00ae1b6a03fc04f061e079c0f58103020a0794368831900fe058c0d7832f060a15f416681d30b2a1b6a0e9c6cd03ce07a41c181d30c1a184c35685c30a7618b4367831d05250b3616782cd15e50cbe03f816306be1b34082836f071a074c07c86cf0c1a038411c85e3059e2b0203fc35f0d9a0c3c08281e703d607941818cad072203e436786db01c208e456582cd00fd0c7600d8874863307940f3830f0461013e187804f016a0c3c0f381eb0206065c05b81050036079401082ed179e0bfc52c810701f62b2a17fc1e703d6071c0e581af06720c0a027c0b5180213042668c0b0af6079c0f581e5169a09441248bb516ee071c2ad81cb174e0ce408a8303035e29ba025c38506ce3192017c04f110a00bc0258a7a85ef0cfc0e942f586ea0a6c2e6865e85e70e4c07981d8827b04f462242f18b22152c30f4029872600a2177c29715890b7622b818308f50b6e0b38b2e85830a743334029893a2ffc01481dc8557027c0dd412989ae04a459f429f89a60f7c3528207161a2d3c1768069027a0214164847516810a0e0568045005109f60ef8339039509ee2ca829e84ef01cc646402980522f2a139c0290d79096e014865a84b300a41604257805215c212ac0290e5d090e0148664844b00a417b42238052192210fc0290485031e01480c6843700a417f420580520952101c0290a6107fe01484dc83c700a427241e1805213820d1c02918f50666014852e832b00a463e41558052133a012c029004904ee64584c3085104ae24f85930b9104a60368d36807b00f40258a62824f010c1e7412589a600b208cc3110f9503a618a85ea81cb029c01f81cc81c7136410340bb89b200b613e805d0059)) (q (ReplayFast.packedGroup 6 0x20d20a7c36d029d06660cc8cf484070d9c15241f783ee1f0a100c5b5190906663448199096d07fe0cc8676808b0db402241f781c21ffa08ec1d50c22047203fc6a300fe240a025c2a30095064609485b881eb0d9c1d2404583963114022838f01ea02b45ff40bb824202ea09fc60d0c1e178c31d826c80eb04fc03a819083e305343a441eb8b2e163401241e98482057204dc09b02e60716048800680e707140ac80af02d60494039817e81cf0f1407340cf8182033c00340af894211440de81db03be09f40888349015d079e22b818302962c8a0f2c5450255078e07780eb000d05260a981c90cde302c19d80c10292055400383390ce207620f0c39302520762059c1d7071e07640ef8181090e014c05981d283af03bc62c41d38216071a0d1c0ef034506660cc8722835f126c5eb41a7884a00920d1c0eb021630120d0c499199106662ed8717088a12ba0cac19b191a12e400683d0831b0f445ee402986da311c05f8c45019a00a20c4c04300da029a0bfc4a117cd02ee11d833b058a098c05d8047000d00f630586a70079039e22184228167014c07380b282f70a8409c40f5893a05740ee4001800203d20b5c001050500a6000802880a70004029415f8002095a0aec00104a90556000824282a3000411241298002088a02fc00100bd0496000821a82430004101411b800207fa08ac00103c5044e00081e0822300040d1410f80020662085c001032904260008204804b00040aa4007804a000600082b9000d015e02b8a8e820f0dac39c40078e42001c3604033893a00ca081c60b0d4e1d745f882ea81f707dc31140f98ac614942b240f78bb62f5207ac0f701ea009412a82e081c70aa406bc88d0465034e2228caa818f11440c440bb8546318a008c011001a0642005c5db001501961ac8064816f0c4c33040b589ee044204ac4a105b901861a280608117175413d407f86be094a03dc385063d01861a8821e80bf174c063405d86ea022a027c64b0111012e11d852c8047008c377403d83aa09d460140398aa2156c14640378936175a011c64b0c161a9c01140338bb6097a000c00106561bb2000cbe300021c82011c1d50e96300a009c5dd0501000638480010026008c01b803302c200e4602871a807300cc00386c280671c041ae800700022ff45f286b30d8e00cc18b86ef00ca192c3628499068d00de0038be50d6d00ce5f286b90037176c186400780020414009801b196e029c2ed84cb098e130426684af088a001c139870f004300f401c40018666008426384cd0bb61bb42d782b117aa2ff4000859e80630ccc155402197ca1b02005c4490ac5001e263801b0892322a000c10503ce004c00d81eb03ca0084176800b064e001c2b78033006200dc181804b04b60ba406981af15322a6c05383e909c62aa425882070cfa0004396404b80621c0201bc031006601f4003856f064e002c0f2838507220e3c1c682e50dfa1c0c36f807b0dea1ba414e811b0bed00c601980070ade0c9c00581050026008c0f280210596012c052805f01ae00c401b833900ba05841e28bdc806f079c0f5859b060900c60828013004207940058327000e017c0698023003600cc02580a5006e0634027838f037a15bc00d81e5004203f42f4848918ca16c40e286ed0aba00c416a82d715ed00de0828327000e07940f381eb060632b41c7803680bf2a6416a8a9e809700cc193810503ce004c00d81eb0042029c08180fb064e07ac0f3800700660414009801b014e040c02581e903ce0e34154828880970794082803781f200dc37180e10df100de56882d5159500ce193878e800f0c9c0f381e5046200cc176800b064e012c00381050672131c26081e70026006c2668021014e00dc0db8d0102de0f94030805f01a605442bd405f95362a7c5538aa3152a2aa455084050d3100de01981050026006c053819705da002c1938007071e0e3419c84c703d607940d7817f05c60f9401b805d153e2a445518a9905a611c202ec013004231140694037820a03e40f381e516a62ce4566803715e900ce0828007071a0c9c176838f0dda1e3c05283e901f2079c0f2805d16a62ce45ad8b5d159a00cc2588af50cf601fc31e841500be2d5a02ec105000e0e3419382ed071e1e3c1f480f9012a105402e8cd5172d017627e84b10cf6315466f8d1b00ba2b5204ac2ed000e0e3c1c68105196e0fa407c809509fa12c433d8c551a3601746348ad2812b07941768b4715b22e3402e80950c42080407086e480ff0fa405d805d016e106c2ad80b500fd02ee0f381e516722d745aa80950f9d02de26381e509fa346c62a867b0a362f0c094406183ce004c00d8021014e07240d780d3152a2a6c5538aa100c2125455440b580ba038a03fc1e703ca2cf459c8b4715962d2402e829e806f0b4c03d400780960c9c005810503ce004c0f481eb00420bb4181800701a6220c4408355153e079454c8013154e1e3c554803315220b7c0d7815c80670b4c01b81a70c7d001e0f3832703d60c0c182800b020a130400981e90036133401082ed037a166c2ca85a10dda1e3c14a807f04b20d542bd80b5038e035c05b8033000d02de0f381e507d20f1405d80b716a62ce457a8a9316a902ee5c18b47171a2a4c57d400780fa079c0f5830302c60c142be81050026006c053830b020602ec003843b085a) (ReplayFast.packedGroup 6 0x24400f85db00360ca4154820906fa17ba048c01b01220422052c377189a2fd204dc3710161007e407801b0406026c41183610036029409481430096186400f87b50f4e0c4414e80b105a61f242b787cd02a6118c24281fc803f208c04d801e825304a4097816d102e20f43f2829d028d05b60e187c4825f0d840b68816825304a400f87be814b026c411801b0eaa0af4188876102861d0443980a50ed1026e00d88370096026a058c361048e0e72052c5d30149026e19482a9012205cc1048c91019e08b406b809b075e16e40588436803f0d640b688188037007c62f87ed025e006c0a4c5df056d006e097801b029205e462f801f03a202a43d741d198be20220bcc12f17fa317c00f88108293317c00f8750825f007c02ac70d101d007e02a801b1002007c0f88767053604bc1028842803f015400f8149107d007e02a801f18ee0744100401f98ee007c1948179188e1a6c112420580aa128c1cb865d0403302c41f41f180aa0814411412f828e206202ac05503e232dc2ed84ab090a12bc222812f0f7907c63e2805583e2088c40081f100aa0804111c5db196e12ac2578485088a04ba100c36105ea1d9a0f8c76303e2176c07f825f15c107c640080550ec60d8417a41af86c20af419b832480ab0b2c23281e103e20d9c1d881af0bc20c84198805483e307842ed8cb7095612bc2428445025e20820f0c8451045036607088008197166c317400584760e34100811b054608ec1c6820101b2085c002812104c502be05780ca80ab01540a685ae81cf110c07383c503e2106c03680cf075a095c246407b855e01ea06cc2a3074502961998291044603642a482f105920244154858b021e31e4172844f014a0782003c175070e001a161c33b0f450ace1e38568850f15142b14271864e16ba0aac5910dad04be0aa8c0a81971ce419c8c05019604ba126c359059d021e1598086840f12f416640bb86da02ea0f0c24d046905ae607816b0f4106ce15481b283bb027c3ef416d862205b209cc2d1069604e2050c0a1050d064e2db842508dd064615e831105f505560a9819308c215d41a1414786b209c20a1c66f028605c40c8815482870e4c0f081dd028e081c24281428233104c625811884e30c44169421b82f20b720f4c2e903d216f20fec5d30b9d05b60b681e483f30fdc62041d9812e07e20d1c21b0b5d021e1c981bf047607f41b482c3010d01d61a58074829b12f425c859e825f02cc0d1814d03b21a1c097426f8e32221a06bc22d01ae21ea12dc62904b507ee19582b903f61bea0e8c719193d06662c7845282cb148c0cc413f82ca04fc0e8827104de18e206dc135025a111c06d4133888e032c0994247857a0d7c32682470c6a0b62173c5d30b2a198c2d585410a8a057a172c5d30a92158a123c64b0c9a190c3518246815f068c05741a7887210d41e481a680ff01fc32642e184ea0b820a1c33b028509d6172827502b90b961ff840b081a2a02171ca8b0e6e0fe454142e18f522a2216fc04d07a10a1e225813484830ae42b241d784120ae407981d705e604e40c08241000e025c143812c83670e0c30586a703aa1d7406f816318a615dc0d942dd813e316a16bc2cd00490b5621c84350796109c00341b3871a06ca169c3770ca50b3e18882d8854f027c153812c858f0ae416342ab89420aaa166c38d04120c9c0898866833721e44434125824a066a0a5c36b0d62052c02981ca83a7155c5fa415d9872310c2038a8a824b09dc085c50d19960a32061c31706b20e6a059c1d7016603ac09281d302160cec061805302ba2fa2132c5d303860d3a0f4c34b067a0b9a000c327055208240718001027207a440d423d84a200040bd41f584ce09941a5823d03ea057418342c38586046a164c2a90abd07e60fc8234858f112c051813681e30aa42a3873281db03b40788006836708240d98138802b0c9c1538209014608ca002c0050029096e062856081230aa40484189882a06220bdc23b02f507961ba82f68257174c09581e50a82096a155c11103b9055e1ad82ee815f128405780c304f902f625081e702ae030c05e81e30222076a0abc4a103ce055c0f1827c82af0dac0ab81cc849b0ebc20f421d8b4a11ea00ac23b0029085629e830104c502ee109823b043a082c1268623044a07040904015842a02ec00a835481770b1c10b80ba81272c7c049429f88a20a9414f80a6854b010c01f8460853f01a40368be6852708bc2878c8085171f1c07088028507057c2d4428180e2019c119427b8ac603e42a640559a4a015213ac411080a29f212dc15f04b509ce1958b9884b7164c12d426d8536200a037c29b00dd07ae42a859703d509a61ae839e84bf03843fe425b8ba616a212cc46917d60be212bc42702150956212843684a702fc12941eb88a2057c0f583c908bd094e066811084a308ec150825084570c9c115425186da19d208cc359023105d60be8174844b02fc112424f80da217a126c23b054609820bac175000d09260ba8147036d01ce1b68c4700e63112121c0bf188d08a6106822e80330064006816080eb01d41444225819a001a0f8c45503e1088e1968549072a174c29085cb0b16048210fc38d0751086e289859e8123082c048886882530e4c11d836d029e081c0f0812902aa1aa40ef4207828e3112102c3890bba0e9a069c84101a6))) (q (q (ReplayFast.packedGroup 6 0x43c06781cd034e05642ae805881cb00144118183012215f40be40ab864e039c05583090586083c068c68f01c902ae19380e703320614055868f014e07341e580410676034429984f281af043c10880d68307016c41f40d1871e19e4182830704220604012810f019e0952059c76700b702cc3cd4005906e1e6c29b836d01a20ac4002805a82fb1a2c4214179907e086c063817882db05b43c0417980361e6a0bbc7ef052e1f5a0b4ca7314ea02a453b403b80760f0a0a0c16902b5005e16f845b0972050400b8c8a82e312e415941559a862f7c2e8414189760f2421440db94ce02bc53140ad94d20504533409382aa02b45c68093172d02b606d80ad170d05b618b880e82b7032c02281ac80430084089877a82ab2e4c5c480a9174104363c18781095a1dfa084c10d021202a406e8c22829f02fc227414b86ee210a089c02110260c4c405405b84ce08fc193811300b502fe2248443106d017640c880f017e0af41b0805c8293208c02787c48287343c009414181ba298209fc0750f35046e08d821e8037006c069402f99de00ba062c0c5045d04ce1e980a0825b330413b81348257297c5c0819f162504a60b480cb035904662a185470505028608c8b97175202845c64119823202bc06e8b8682332e540548b8a821b307c61280a11851042660e80af1835041e1f4843c8033101c00c40f38812006206ec4050031036e20080188197120400c40c187fa006205bc3fb003102be1fc8018815b0fd400c40a987de0062050c3ed0031024e1f580188113104400c408788160062042c37b035d020e1c680ca8103028c056407783da02ba002c2b1000901d6082800680e3174c0aa40658992081a02ec379027d016e1c781f480a7014c2ea8bd4804305b4010405997f608d2029c12b107d01160418018805f00bc5e08562806b042421180188067016c2b040218ef20c443b940138842053c00c401180260bcc01a82ad01e600440508a550032027c0968135006604a4010403381e600440298393021a077a008c053010e00d407982f3055a075c2b68011008a075c1c980f3055a0bcc01a8053006601940ef8489037e041c1b586b10a02052c1aa8085012601dc09a844b0055011606d80850089014e0eb805305e6058c01a80f302820ad402e82b501e60bcc0b1803502820ab402c813300e203cc15a8035055a04cc03a406581e600d415a82ad03ae014c195806502661dfc0388075902e20ec05b880c80e303cc0a082b510790196195803505e60ad40eb80f302c6050402c405d8ee61dec3c4877903221e1a02cc7910f2a1e7c3c981910f39014e17980f302e205dc15380530181011607982ad07260cac07880dd028615cc0f44033857e01d2017c41d005e0062015c021003300640a488308033207c00c8bfd1061006641981870eb600cc00c802b05d61abc2f8805d0fc100ae418802b0f7500ce01987bb031a20c40c38797000e15f402282c10c961df430580810eba058c0d0882c808b00643f04033906200ae019882880331e5c62487970032011440a802b02b620aa022c0190f2e05e43bf835d00b203a432586a70826034c3dc81f3106205e40c381e70052311c11282531a7e09bc038832b046100663cb81790efe006402280651029011600c818d048a20c4022817d01521eb2032c8310bb60d74074830d0f59006600c8187000e1e5a00cc35900321e5c04487bb06b220c4032882c811306343bf876b00960bd43b74019906200640698119102a01143cb40198596061c418808900321e5a044c0730f2d01961bb80890c961a9c18b806505d6060c0f2418d8eb6061e5f2883081030204417418382c615f40d080d282fb1fac00187d482f716642a382170a2d013e02a817b06ea05f45fb804f0366210a0bec05506ea0224325860b075620620bdc70d101e03641ba817b0186192c305853e82f70a6c400417994e2007a0bac3d109da0f3a0b0c35d06c61f720aec44b01460b1c09a85630aca03cc07780c50525054e0a984a103b6060c029827c82a7128407781868217042c1f1414f829e05740a98161150905ce0b381690f6501360c68bdd009a31420b6c315062e201a0b5c16b0fee0e04413416b86ee0dcc4024157862e01fe1b9823900fe055a015c31b005505860ae83f5151905760a7815308160fcc5434153881e10340fc414f85c61cdc20883fb187d051e0d48b1881fb0ddc0e940d588a2115c0b040c9812a078a05fc8190f020c4c40740ad857208ca023c4e90ac900661b68029188e311412980bf003203f469f40038542000c431838d0426150c16b80058a6a21ba001c003047a0c9c06482a102f60a0464e400382f60a84104800304ba08ac056812310a1000e0bd80ad0542218c11d838d0006098c07d8047023603540e080ec8007149c29a80030009050e08d8061051d04be03683e481832f943cd4031806205ac0ee40078036034c07b801b01a620fc0a982f908a207246058469106e1d2419d80490182050c003817500da04bc2d1847c828719bc0da81c7018205d2097c15308a2302c1528259049206dc0be80ce825310b4594410985c209d4084815d080630ea084c40f0e55024630b87570e8a0a5c3a7401f829e090c199801b01a605d412481c50371006e62f801f17fa006c23285db0122042415483330bde0df469281a28213) (ReplayFast.packedGroup 6 0x6c0008537066a1dfc0118a710f19008e012831710190086002801b004214dc09081991071008600387670026001400d80210efe043c0cc87848043008c0f0801106ba210c01d839f0c960084019803d100100860f08011000e1d9c421801b0a4e00ec1ae839f0c9a1a8c48180fd004213fc002832700b60ae46098c1709aa146433f86450881008e0f08399000a00043cd80270046017417e87c0804707841cc8011000e1d9c009884300b6199c325860b03aa037c011402783c21e6c18b8005004e05da019c0010f4e0a5c3d540318002199c325860b0eba1f12012c35d03c90046002832705ce20fa002c1e10732001c3b3801300b6000415c8011107e174c02982870ac603e40188025008e00cc2e285c702e205540024033800e1d9c15c801303c20e6400885d300b603e41438283107d00c600387670572016c00981e1073200442e980f9107e0a1c0af858b0b51006e003876700b609042ee88230002006c3e2402f8b360c9c15c8083041221fc16280e301d9006e003876700b609042e980130bba0ae42b0853b108601e400d40239046006e00d884280430d743a1401b8f360d7400d80210e86009c0b6402180421e6c00d80070ece0ae429d88370caa15842938023004f0bf441f402390021e043f3880f052e055a010c01b0042009c003876705720d741048022804f001c3b3801b05720c3c09c402180021f1200dc011000e1d9c009c05b00610046411878106ba0164000c0010656006a000c01b000e1d9c02d800100220ae40ec802118ea004c04780a30432320425c82730265008600387670036009c15c8233013e0084411875900ad008600387670036008405e879a8043210400387670036009c00082b9045a07cc0b08233013e01f40408021002200d401788130fe61de401987d8806b001c3b382b9104e20143c187e90067032c3a6402f8b0e104c07e86ab0ef60404094402785720d92010c0070ece000400d8397002201c40fd805e8037001c3b3805b00020ae400d8021026a04dc119825b0469008600d80070ece211402d80010146027c0108b8316fe021c5c0401b800e1d9c019801b02a61e6a00dc0070ece00cc00080270036025c11384a1009e016c00882b901d6048c0f182ab0222115c19c8345043a0984120827b03de1ce43cd401b80b60ae409a8137003600bc120401b857204d42d28095006a006c0f1402780b60ae40ae80a3058e009c2d280c9026900ce003876700b6000400882b900aa028c163813501de004c0198c750189015602a80070ece016c15c812d0126006c1e983d100ee1e6a00dc2b9012e006a02ac4b9000e1d9c02d82b900aa028c0a1813480ab001c3b38001009e12ec25c805b00220ae402a84e919610156050812f0069013e02d82b90ba6014c02f815d025a011c0504007908a001a01dc14b06ea0dcc1b8807f03862fdc3da40078f36208c08280070f02013c3e28055107e0214039810510461c3400380010076174c02b80850f02013c02e835d103a0e7c3278101107e01ec3f3809b0ade20dc628814500e90216000803b0ba60414411870d000e1e04027805d06ba20741cf864b0d4e034c4218413103100ee411813f010a041401d8265000217f41ae87810e1a044c134864b0c9a18d4351881900aa0af438f884310020a6c13c857d0b0a16042d4856f1206093405884df02ca1d0a01dc13f0f020244082883f010a02943cd80e7008a0aa413580010e1a044c03d8c19185a29e411382211676304426c84fd0a3219f433d8c7118aa00ec1e08c210312309a052c04b0f3502461548085038604140a785630a7604fc3c0808500021c34089835d0e86210a030c0610235021609f81490f0101ee336882280eb06fc07380450356058c0f58855032605fa02ec19702260c5c00087b080af000440c402d94a600b409540039892000a024c07d025606740a3401b809204da004c01b006e016c3b3813f00b6006c01b80090ece16ec411804f0219002601b85d900121e6a00dcbfd00b6006c3cd8057014a024202bc05b029e015c00d82950bb21e6c1b3852d046e1d9c06c870d00ba0c8c03a405d8ece04fc386805c80eb1fbc3f98053010a034a02bc79b00b602cc00dc79b016a0e6402d876700ea006c070807a8037016c0e787670e1a01d400d80bf0876053c07f8c4915a62b3c05583af0ab610b402b40b58f3603d4411401b80361e6a03dc0b50ee101763c0807b00b902d602787f68037006c02d80a59892053a00dc83f00b6006c3cd80b310021e0402d8767017e10ec05240b38ece0a5430b8367071502ae3e980a50ed9006e1dd879b08d2006a052c04500c501fe3d580010fe5016e2268447106d01664218823103203a43e24005831e18cc58b8b1b01522c52000c1310fc620fc002800100b2016c0484059907e02cc02c870d101a208c0bc80590efe00040b58327000a20fc06380d302c20e3c3f380c30c9e040432586a70c9a0c5c3fd883d0e3a01fc05285c10a5614a42be85830afe07fc335867d016a305c619855d0c5a30c415d8107060e058c0ad4059800220fc0bc81830ece1e6c0738059008a1e0202cc179000a060c41f870d01221e6c07383270332031c1c780e504e202ac02c81850302033c0ac855901ad056616a8a550aba08d41d7816880b30c9c0cc8309060e0b0c108820f058a)) (q (ReplayFast.packedGroup 5 0x8c004800f052a0054422811706da0034068806d00d601a400b853d004a08b40698327019605cc564400d80b6005405f8011000e1dfc0168045004606f407f8849149e294405780dd149a0034525400f908a002405f8011000e1dfc016804508761edc00787c7002a047c30286510ccd005600880070efe02fc02d8026801f10ec00880070efe00b405f804500121edc018805b002a193c080801f0f660c540a08053001d005600a87b68063047c3028651002b0d7400a801f0f650026016800900620a2c4228011000e1dfc05f8045087600cc08f8825100618141ae865100dd00ce0168009006221141368824806300b400880070efe02fc0228023087600c41b6803309ce0472019c0e10ff100c601688450022001c3bf80bf008a10ec01880630ff100c601887db05361f42018c29d05321fd2016c05b000e1d7a013c00b00022eb4065800e804b009c0934023800e1e6200bc02d15a500561b8863680230054000800b002e0ccc2d785b117be009400840178666002c01180070b62005c0218bea802f000466080a08027001c3c5400f83ee1d92006c1950026005c0ba800f001a322c09d84b9079a11640264017802e09fa017cccb07c608ba016cad501522b62015c1a9016e06940cf8089185e2c2c0d88b34803302b400c808901e62e2a00ccba900322e32014c0db011203045ca402780260a7a012c16f0375008e0058004800303dc0004021806e000200fc08b0001006e1868000802b32dc000401389320002005c5db0001001e2228000800b12bc000400386da001400180010bb605442c680fb0229000e00080050006082c104825114e2007c1b68029188a000424c8c7f00350016000800300520824538801f031e012c3bf820d04160a841b6823b0026001c05d82850016085400240138002082401b820d04420052001c0011956000422480030025006e06a847a80270a841b6823b1892085400080f7024a0042001c2a100020db4538823b0052072c39a8289072a00040148a7106da072c39a828d0026188c11380028027000401c854f095d000e000836d03960334538801f0026000c00d8cb7014d006e03380f1002b00042ed885680270004001801314e2007c24c8015007e035423c824f095100561b68c4480270004538801f06da00a409e818a8023107c0154007809200b2002c00507ca00aa002cc79083d000600387670572006c0028327000200540328209005e0494116817b09d60182000c1e10022210c00283270036149c010859904220c240b180010026040c35087531205004e421803300610006002832700421664108830902c6001c3b381e10026) (q (ReplayFast.packedGroup 3 0xac53440018012004402d80bf03360aa4001800d0216005c00080090022016c05f82a90336042c007826b000e1dfc06980cb02ce004c05380b90082023454b8b2701322cda009c0cb00a201a45988b3309222cda006c01100b602fc0058021000e02740938043004a0f441648575001a0462007c011000e1dfc05f805b0212010c01280a701a601a406582da8007004402d80bf001600240cd82a902160084003877f0026000c0848127008600941e880a701a615d403480cb003a00362d883270299000e02d80bf0012000c3db873f053a1e92001c01100060db419581f304960342004c011000e1dfc05f805b01fe) (ReplayFast.packedGroup 1 0x160014005801b108a02fc000801900120aa405f80010022001c29e877f045208bc01780291752))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18976 : (runProg 6 (evenMask 217) (s18976,get4 s18976 0) p18976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h39 h46 h56 h62 h64 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u62 (R u46 (R u45 Z2332 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2335 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2337 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2339 45) 46) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s18976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5561 u39 39) u48 48) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),Z6584,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,(R Z7547 u108 108),Z1830,Z1830⟩,Z3385⟩,⟨⟨Z148,(R (R Z6042 u16 16) u80 80),Z148,Z148⟩,⟨Z1181,(R Z6842 u116 116),Z1181,Z1181⟩,Z2251,Z3797⟩,⟨⟨(R Z351 u103 103),(R Z6232 u64 64),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1406,Z7202,Z1406,Z1406⟩,(R u49 Z2587 49),(R (R Z4438 u39 39) u103 103)⟩,⟨⟨Z550,(R Z6422 u108 108),Z550,Z550⟩,⟨(R u29 Z1568 29),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z3012,(R (R (R Z5031 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5725 u39 39) u42 42) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1023 84),(R (R Z6632 u108 108) u116 116),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z7651 u64 64),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,Z3500⟩,⟨⟨Z185,Z6086,Z185,Z185⟩,⟨(R u84 Z1228 84),(R (R Z6936 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u109 Z2421 109),Z3873⟩,⟨⟨(R Z379 u16 16),Z6276,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1445,Z7309,Z1445,Z1445⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z4630 u39 39) u48 48) u103 103)⟩,⟨⟨Z575,Z6460,Z575,Z575⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z7462 u16 16) u80 80) u116 116),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u124 Z3079 124),Z5208⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5823 u39 39) u48 48) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z6692,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),(R (R Z7776 u108 108) u116 116),(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2054 u38 38) u39 39) u48 48) u56 56)⟩,Z3585⟩,⟨⟨Z282,Z6132,Z282,Z282⟩,⟨(R u93 Z1286 93),(R (R Z7038 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2510 113),(R (R Z4018 u39 39) u103 103)⟩,⟨⟨(R u65 Z447 65),(R (R Z6318 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R (R Z7402 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u120 Z2815 120),(R Z4779 u48 48)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6500,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1736 u42 42),(R Z7494 u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z5285 u39 39) u42 42) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5992,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R (R Z6783 u16 16) u80 80),Z1142,Z1142⟩,(R (R Z2184 u108 108) u110 110),Z3644⟩,⟨⟨Z308,Z6184,Z308,Z308⟩,⟨Z1353,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1353,Z1353⟩,(R u49 Z2530 49),Z4210⟩,⟨⟨Z509,Z6366,Z509,Z509⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7419 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u120 (R Z2889 u116 116) 120),(R (R Z4871 u38 38) u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6550,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1813 u103 103),Z7519,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z3310 120),(R (R Z5465 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5600 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z967 84),Z6594,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1834,(R (R Z7556 u64 64) u116 116),Z1834,Z1834⟩,Z3434⟩,⟨⟨(R Z165 u20 20),Z6052,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1195,(R Z6856 u108 108),Z1195,Z1195⟩,(R u109 Z2320 109),Z3813⟩,⟨⟨Z356,Z6244,Z356,Z356⟩,⟨Z1410,Z7213,Z1410,Z1410⟩,(R u49 Z2591 49),(R (R Z4522 u39 39) u103 103)⟩,⟨⟨Z557,Z6430,Z557,Z557⟩,⟨(R u93 Z1582 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z3023 u60 60),(R Z5050 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5753 u38 38) u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1032 84),(R Z6644 u108 108),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1920 u103 103),(R (R Z7667 u108 108) u116 116),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3506⟩,⟨⟨Z194,Z6094,Z194,Z194⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,(R (R (R Z2483 u80 80) u108 108) u110 110),Z3881⟩,⟨⟨Z392,(R Z6292 u64 64),Z392,Z392⟩,⟨(R u124 Z1449 124),(R Z7314 u116 116),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u62 Z2743 62),(R Z4706 u48 48)⟩,⟨⟨Z585,(R Z6470 u116 116),Z585,Z585⟩,⟨(R Z1656 u80 80),(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u124 (R (R Z3099 u108 108) u116 116) 124),Z5224⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5960,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z6733 u16 16) u80 80),Z1107,Z1107⟩,(R u120 Z2073 120),Z3613⟩,⟨⟨Z287,(R Z6142 u108 108),Z287,Z287⟩,⟨(R u93 Z1299 93),(R Z7061 u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2515 113),(R Z4050 u14 14)⟩,⟨⟨Z489,(R (R (R Z6328 u16 16) u80 80) u116 116),Z489,Z489⟩,⟨(R u93 Z1492 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u120 Z2822 120),Z4816⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6518,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1755,(R Z7500 u64 64),Z1755,Z1755⟩,Z3258,(R (R Z5293 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6002 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,(R (R (R Z6787 u16 16) u80 80) u116 116),Z1147,Z1147⟩,Z2198,Z3651⟩,⟨⟨(R Z325 u39 39),Z6196,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1357,Z7086,Z1357,Z1357⟩,(R u113 Z2554 113),Z4318⟩,⟨⟨Z522,Z6382,Z522,Z522⟩,⟨(R u93 Z1531 93),(R (R Z7423 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2921 113),(R Z4897 u48 48)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6560,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,(R Z7524 u108 108),Z1818,Z1818⟩,Z3320,(R Z5502 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5631 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R Z6604 u108 108),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1838,(R Z7577 u64 64),Z1838,Z1838⟩,Z3464⟩,⟨⟨(R u84 Z175 84),Z6064,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1199,(R (R Z6902 u16 16) u80 80),Z1199,Z1199⟩,(R u109 Z2324 109),Z3830⟩,⟨⟨Z363,Z6254,Z363,Z363⟩,⟨Z1414,(R (R Z7295 u16 16) u80 80),Z1414,Z1414⟩,(R u113 Z2615 113),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z562,Z6438,Z562,Z562⟩,⟨(R u93 Z1592 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 Z3030 124),(R (R Z5122 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5763 u39 39) u48 48) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z6660 u116 116),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1969,(R Z7706 u116 116),Z1969,Z1969⟩,Z3547⟩,⟨⟨(R u65 Z233 65),Z6106,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z6949,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,(R u49 Z2490 49),Z3973⟩,⟨⟨Z402,(R (R Z6300 u16 16) u80 80),Z402,Z402⟩,⟨(R u124 Z1458 124),(R Z7355 u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u120 Z2764 120),(R Z4744 u42 42)⟩,⟨⟨Z594,Z6478,Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u124 (R (R Z3104 u108 108) u116 116) 124),(R Z5242 u48 48)⟩⟩,⟨⟨⟨Z88,(R (R Z5970 u16 16) u80 80),Z88,Z88⟩,⟨Z1114,(R Z6742 u116 116),Z1114,Z1114⟩,(R u109 Z2110 109),Z3617⟩,⟨⟨Z293,Z6150,Z293,Z293⟩,⟨Z1316,(R (R Z7071 u16 16) u80 80),Z1316,Z1316⟩,Z2522,(R Z4138 u14 14)⟩,⟨⟨Z497,(R (R Z6338 u16 16) u80 80),Z497,Z497⟩,⟨(R u93 Z1497 93),(R (R Z7411 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u120 Z2869 120),(R (R Z4830 u39 39) u103 103)⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z6534,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1761,(R Z7506 u116 116),Z1761,Z1761⟩,Z3263,(R (R Z5423 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6012,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z6809,Z1154,Z1154⟩,Z2230,Z3756⟩,⟨⟨Z332,Z6204,Z332,Z332⟩,⟨Z1369,(R Z7094 u64 64),Z1369,Z1369⟩,(R u113 Z2558 113),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z539,Z6404,Z539,Z539⟩,⟨(R u29 Z1554 29),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u124 Z2975 124),(R Z4974 u48 48)⟩,⟨⟨(R Z907 u20 20),(R Z6568 u64 64),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1822,(R Z7530 u64 64),Z1822,Z1822⟩,Z3339,Z5522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5682 u39 39) u48 48) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z6616,Z988,Z988⟩,⟨Z1857,(R Z7642 u64 64),Z1857,Z1857⟩,Z3491⟩,⟨⟨Z180,(R Z6074 u108 108),Z180,Z180⟩,⟨Z1204,(R (R Z6932 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2409 109),Z3857⟩,⟨⟨Z372,(R Z6266 u108 108),Z372,Z372⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z4592 u38 38) u39 39) u103 103)⟩,⟨⟨Z567,Z6452,Z567,Z567⟩,⟨Z1606,(R (R Z7456 u16 16) u80 80),Z1606,Z1606⟩,(R u124 Z3034 124),(R (R (R (R Z5157 u14 14) u38 38) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5797 u38 38) u42 42) u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z6668 u116 116),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1976 u110 110),(R Z7742 u116 116),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3574⟩,⟨⟨(R Z268 u14 14),Z6118,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z6954,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,(R u113 Z2506 113),Z3982⟩,⟨⟨Z406,(R (R Z6310 u16 16) u80 80),Z406,Z406⟩,⟨(R u93 Z1484 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2785 u126 126),Z4770⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6488,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z5268 u38 38)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5980,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,(R (R Z6779 u16 16) u80 80),Z1134,Z1134⟩,Z2170,Z3635⟩,⟨⟨Z297,Z6162,Z297,Z297⟩,⟨Z1329,(R (R (R Z7076 u16 16) u80 80) u116 116),Z1329,Z1329⟩,(R u49 Z2526 49),(R (R (R Z4158 u14 14) u39 39) u103 103)⟩,⟨⟨Z503,Z6350,Z503,Z503⟩,⟨(R u29 Z1501 29),(R (R Z7415 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u120 Z2881 120),(R Z4859 u38 38)⟩,⟨⟨(R Z771 u80 80),(R Z6542 u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1788 u39 39),Z7513,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 Z3299 120),(R Z5449 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6030,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,(R Z6828 u64 64),Z1161,Z1161⟩,(R Z2237 u108 108),Z3769⟩,⟨⟨Z347,Z6216,Z347,Z347⟩,⟨Z1382,(R (R Z7192 u16 16) u80 80),Z1382,Z1382⟩,(R u49 Z2577 49),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨Z544,Z6414,Z544,Z544⟩,⟨(R u29 Z1564 29),(R (R Z7432 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u124 Z2988 124),(R Z4997 u48 48)⟩,⟨⟨(R u84 Z923 84),(R Z6576 u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1826,Z7536,Z1826,Z1826⟩,Z3357,(R (R (R Z5551 u38 38) u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5565 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z958 u20 20),Z6586,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1831,(R Z7550 u108 108),Z1831,Z1831⟩,Z3392⟩,⟨⟨Z159,(R (R Z6044 u16 16) u80 80),Z159,Z159⟩,⟨Z1184,Z6848,Z1184,Z1184⟩,(R (R Z2266 u42 42) u60 60),Z3799⟩,⟨⟨(R Z352 u103 103),(R (R Z6234 u16 16) u80 80),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1407,Z7203,Z1407,Z1407⟩,(R u49 Z2588 49),Z4466⟩,⟨⟨Z551,(R Z6424 u108 108),Z551,Z551⟩,⟨(R u29 Z1569 29),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z3016,(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5727 u39 39) u48 48) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1026 84),(R Z6636 u108 108),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z7653 u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3501⟩,⟨⟨(R u84 Z186 84),Z6088,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u120 Z1231 120),(R (R Z6937 u16 16) u80 80),(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u109 Z2424 109),Z3874⟩,⟨⟨Z380,Z6280,Z380,Z380⟩,⟨(R u124 Z1446 124),Z7310,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2682 49),(R (R (R Z4631 u39 39) u48 48) u103 103)⟩,⟨⟨Z579,Z6462,Z579,Z579⟩,⟨(R Z1653 u80 80),(R (R Z7463 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u124 Z3082 124),Z5211⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5831 u39 39) u48 48) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z6696,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u120 Z2068 120),(R (R Z7797 u108 108) u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3589⟩,⟨⟨Z284,Z6134,Z284,Z284⟩,⟨(R u93 Z1287 93),Z7039,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2511 113),(R Z4022 u42 42)⟩,⟨⟨Z455,(R (R (R Z6322 u16 16) u80 80) u108 108),Z455,Z455⟩,⟨(R u93 Z1489 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u120 Z2817 120),(R Z4804 u38 38)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6508 u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7495 u116 116),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R (R Z3237 u47 47) u61 61),(R (R Z5286 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5994,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1143,(R (R Z6784 u16 16) u80 80),Z1143,Z1143⟩,(R (R Z2185 u108 108) u110 110),Z3645⟩,⟨⟨Z321,Z6186,Z321,Z321⟩,⟨Z1354,Z7082,Z1354,Z1354⟩,(R u49 Z2531 49),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨Z512,Z6368,Z512,Z512⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7420 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u120 (R Z2891 u116 116) 120),(R (R (R Z4876 u39 39) u42 42) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6554,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1814 u103 103),Z7520,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3317,(R (R Z5474 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5603 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z968 84),Z6596,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1835,Z7558,Z1835,Z1835⟩,Z3460⟩,⟨⟨(R Z166 u20 20),Z6054,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1196,(R Z6857 u116 116),Z1196,Z1196⟩,(R u109 Z2321 109),Z3818⟩,⟨⟨Z357,Z6246,Z357,Z357⟩,⟨Z1411,(R Z7259 u116 116),Z1411,Z1411⟩,(R u113 Z2612 113),Z4550⟩,⟨⟨Z559,Z6432,Z559,Z559⟩,⟨(R u93 Z1583 93),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z3026 124),(R (R Z5064 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5754 u38 38) u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1036 84),(R Z6648 u108 108),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1962,(R Z7671 u108 108),Z1962,Z1962⟩,Z3527⟩,⟨⟨(R u1 Z195 1),Z6096,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u120 Z1236 120),(R (R Z6943 u16 16) u80 80),(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3883⟩,⟨⟨Z395,(R (R Z6294 u16 16) u80 80),Z395,Z395⟩,⟨(R u124 (R u84 Z1454 84) 124),Z7318,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u62 Z2752 62),Z4737⟩,⟨⟨(R Z586 u16 16),(R Z6472 u116 116),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1657 u80 80),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u124 (R Z3100 u116 116) 124),(R Z5230 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5962,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,Z6738,Z1108,Z1108⟩,(R u120 Z2075 120),Z3614⟩,⟨⟨Z288,(R Z6144 u108 108),Z288,Z288⟩,⟨Z1307,(R (R Z7068 u16 16) u80 80),Z1307,Z1307⟩,(R u113 Z2517 113),(R Z4086 u38 38)⟩,⟨⟨Z491,(R (R Z6330 u16 16) u80 80),Z491,Z491⟩,⟨(R u93 Z1493 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2831,(R (R Z4818 u39 39) u103 103)⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6520,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1756,Z7502,Z1756,Z1756⟩,Z3259,(R Z5298 u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6004 u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z6788 u16 16) u80 80),Z1148,Z1148⟩,Z2199,Z3690⟩,⟨⟨Z328,Z6198,Z328,Z328⟩,⟨Z1359,(R Z7088 u108 108),Z1359,Z1359⟩,(R u113 Z2555 113),Z4330⟩,⟨⟨Z524,Z6386,Z524,Z524⟩,⟨(R u93 Z1532 93),(R (R Z7424 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2933 113),Z4927⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6562,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R Z7525 u116 116),Z1819,Z1819⟩,Z3324,Z5511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5658 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z972 84),(R Z6606 u116 116),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1845,Z7635,Z1845,Z1845⟩,Z3465⟩,⟨⟨(R u84 Z177 84),Z6066,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1200,Z6903,Z1200,Z1200⟩,(R u109 Z2325 109),Z3850⟩,⟨⟨Z365,Z6256,Z365,Z365⟩,⟨Z1416,(R (R Z7296 u16 16) u80 80),Z1416,Z1416⟩,(R u113 Z2616 113),Z4586⟩,⟨⟨Z563,Z6440,Z563,Z563⟩,⟨(R u93 Z1593 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z3031 124),(R (R Z5133 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5767 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1040 84) u116 116),(R Z6662 u116 116),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1972 u110 110),(R (R Z7722 u64 64) u116 116),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3550⟩,⟨⟨Z244,Z6108,Z244,Z244⟩,⟨(R u120 Z1243 120),Z6950,(R u120 Z1243 120),(R u120 Z1243 120)⟩,(R u49 Z2492 49),Z3974⟩,⟨⟨(R Z403 u80 80),(R (R Z6302 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z7363 u108 108),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u120 Z2772 120),Z4745⟩,⟨⟨Z599,Z6482,Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7479 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u109 (R u93 Z3147 93) 109),(R (R Z5250 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5972 u16 16) u80 80),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1117,(R (R Z6764 u16 16) u80 80),Z1117,Z1117⟩,(R u109 Z2115 109),Z3619⟩,⟨⟨Z294,Z6154,Z294,Z294⟩,⟨Z1321,(R (R Z7072 u16 16) u80 80),Z1321,Z1321⟩,(R u49 Z2523 49),(R Z4146 u14 14)⟩,⟨⟨Z498,(R (R Z6340 u16 16) u80 80),Z498,Z498⟩,⟨(R u93 Z1498 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u120 Z2870 120),Z4843⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6536,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1762,Z7510,Z1762,Z1762⟩,(R u124 (R u120 Z3295 120) 124),(R Z5426 u48 48)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6014,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,Z6819,Z1155,Z1155⟩,Z2232,Z3763⟩,⟨⟨Z334,(R Z6206 u108 108),Z334,Z334⟩,⟨Z1370,(R (R Z7188 u16 16) u80 80),Z1370,Z1370⟩,(R Z2574 u116 116),(R (R Z4340 u39 39) u103 103)⟩,⟨⟨Z541,Z6408,Z541,Z541⟩,⟨(R u29 Z1555 29),(R (R Z7429 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u124 Z2976 124),(R Z4986 u48 48)⟩,⟨⟨(R u84 Z920 84),Z6570,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1823,(R Z7532 u108 108),Z1823,Z1823⟩,Z3351,(R Z5527 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5693 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),Z6620,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z7643,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z3495⟩,⟨⟨(R u84 Z181 84),(R Z6076 u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1209,(R (R Z6933 u16 16) u80 80),Z1209,Z1209⟩,(R u109 Z2411 109),Z3861⟩,⟨⟨(R Z374 u16 16),(R Z6268 u108 108),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u84 Z1441 84),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4594 u38 38) u42 42)⟩,⟨⟨Z568,Z6454,Z568,Z568⟩,⟨(R Z1627 u16 16),(R (R Z7459 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u124 Z3035 124),(R (R (R (R Z5167 u14 14) u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5802 u38 38) u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z6676,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,(R (R Z7748 u108 108) u116 116),Z2030,Z2030⟩,Z3575⟩,⟨⟨(R Z270 u38 38),Z6120,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1254,Z6955,Z1254,Z1254⟩,(R u113 Z2507 113),Z3990⟩,⟨⟨(R u1 Z408 1),(R (R Z6312 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),(R (R Z7399 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2787,Z4773⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6494,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1712,Z7490,Z1712,Z1712⟩,Z3211,(R (R Z5269 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5986,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1137,(R (R Z6780 u16 16) u80 80),Z1137,Z1137⟩,Z2171,Z3639⟩,⟨⟨Z298,Z6164,Z298,Z298⟩,⟨Z1347,(R (R Z7077 u16 16) u80 80),Z1347,Z1347⟩,(R u49 Z2527 49),(R Z4186 u14 14)⟩,⟨⟨Z504,Z6354,Z504,Z504⟩,⟨(R u29 Z1502 29),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u120 Z2882 120),(R (R Z4860 u39 39) u103 103)⟩,⟨⟨(R Z772 u80 80),(R Z6544 u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1789,(R Z7515 u108 108),Z1789,Z1789⟩,(R u124 (R u120 Z3307 120) 124),(R (R Z5456 u39 39) u103 103)⟩⟩,⟨⟨⟨Z139,Z6034,Z139,Z139⟩,⟨Z1165,Z6839,Z1165,Z1165⟩,(R Z2238 u108 108),Z3793⟩,⟨⟨(R Z348 u103 103),Z6218,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1383,(R (R (R Z7196 u16 16) u80 80) u116 116),Z1383,Z1383⟩,(R u49 Z2578 49),(R (R Z4392 u39 39) u103 103)⟩,⟨⟨Z545,Z6416,Z545,Z545⟩,⟨(R u29 Z1565 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2997 u126 126),(R Z5007 u48 48)⟩,⟨⟨(R u84 Z924 84),(R Z6578 u116 116),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1827,Z7537,Z1827,Z1827⟩,Z3359,(R (R Z5554 u38 38) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5580 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z959 u20 20),Z6588,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1832,(R Z7554 u116 116),Z1832,Z1832⟩,Z3395⟩,⟨⟨(R Z162 u20 20),Z6046,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1192,(R Z6849 u108 108),Z1192,Z1192⟩,(R u109 Z2318 109),Z3800⟩,⟨⟨Z353,Z6238,Z353,Z353⟩,⟨Z1408,Z7204,Z1408,Z1408⟩,(R u49 Z2589 49),Z4514⟩,⟨⟨Z555,(R Z6426 u116 116),Z555,Z555⟩,⟨(R u93 Z1580 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z3017,(R (R Z5037 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5731 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1027 84),(R Z6638 u108 108),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1905 109),(R Z7654 u116 116),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3503⟩,⟨⟨(R u84 Z187 84),Z6090,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1232 84),(R (R Z6938 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2469,Z3875⟩,⟨⟨Z383,Z6284,Z383,Z383⟩,⟨(R u84 Z1447 84),Z7311,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2708 113),(R (R (R Z4632 u39 39) u48 48) u103 103)⟩,⟨⟨Z580,(R Z6466 u108 108),Z580,Z580⟩,⟨Z1654,(R (R Z7464 u16 16) u80 80),Z1654,Z1654⟩,(R u124 Z3085 124),(R (R Z5214 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5954,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z6704,Z1095,Z1095⟩,(R u120 Z2070 120),Z3591⟩,⟨⟨Z285,Z6136,Z285,Z285⟩,⟨(R u93 Z1292 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2513 113),Z4026⟩,⟨⟨Z459,(R (R (R Z6324 u16 16) u80 80) u108 108),Z459,Z459⟩,⟨(R u93 Z1490 93),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u120 Z2818 120),(R Z4808 u48 48)⟩,⟨⟨Z714,(R Z6512 u116 116),Z714,Z714⟩,⟨Z1749,Z7498,Z1749,Z1749⟩,Z3254,(R (R (R Z5287 u39 39) u48 48) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5996,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1144,(R (R Z6785 u16 16) u80 80),Z1144,Z1144⟩,Z2189,Z3647⟩,⟨⟨(R Z322 u39 39),Z6192,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1355,Z7084,Z1355,Z1355⟩,(R u49 Z2532 49),(R Z4234 u48 48)⟩,⟨⟨Z518,(R Z6374 u108 108),Z518,Z518⟩,⟨(R u93 Z1527 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u120 (R Z2892 u116 116) 120),(R (R Z4877 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R Z7521 u64 64),Z1815,Z1815⟩,Z3318,(R (R Z5476 u38 38) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5620 u38 38) u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),(R Z6600 u64 64),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1836,Z7559,Z1836,Z1836⟩,Z3462⟩,⟨⟨(R Z167 u20 20),Z6058,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1197,(R (R Z6863 u108 108) u116 116),Z1197,Z1197⟩,(R u109 Z2322 109),Z3823⟩,⟨⟨Z359,Z6248,Z359,Z359⟩,⟨Z1412,(R (R Z7293 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2613 113),(R Z4556 u38 38)⟩,⟨⟨Z560,Z6434,Z560,Z560⟩,⟨(R u93 Z1590 93),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 Z3028 124),(R (R Z5068 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5761 u39 39) u42 42) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1037 84) u116 116),(R Z6654 u116 116),(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1963,(R (R Z7677 u64 64) u116 116),Z1963,Z1963⟩,Z3528⟩,⟨⟨(R u65 Z221 65),Z6102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 Z1237 120),Z6946,(R u120 Z1237 120),(R u120 Z1237 120)⟩,(R (R Z2485 u80 80) u110 110),Z3885⟩,⟨⟨(R Z400 u80 80),(R (R Z6296 u16 16) u80 80),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1456 84),Z7323,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R Z2757 u38 38) u56 56),Z4739⟩,⟨⟨(R Z590 u16 16),Z6474,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1658 u80 80),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u124 (R (R Z3102 u108 108) u116 116) 124),Z5237⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5964,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1111,Z6739,Z1111,Z1111⟩,(R u120 Z2076 120),Z3615⟩,⟨⟨Z290,(R Z6146 u116 116),Z290,Z290⟩,⟨Z1309,(R (R Z7069 u16 16) u80 80),Z1309,Z1309⟩,(R u113 Z2519 113),(R Z4122 u14 14)⟩,⟨⟨Z492,(R (R Z6332 u16 16) u80 80),Z492,Z492⟩,⟨(R u93 Z1495 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2839 u103 103),Z4820⟩,⟨⟨(R Z722 u110 110),Z6524,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1759,Z7503,Z1759,Z1759⟩,Z3260,(R Z5306 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6008 u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1149,(R (R Z6789 u16 16) u80 80),Z1149,Z1149⟩,Z2209,Z3691⟩,⟨⟨Z329,Z6200,Z329,Z329⟩,⟨Z1360,(R Z7089 u116 116),Z1360,Z1360⟩,(R u113 Z2556 113),(R Z4334 u38 38)⟩,⟨⟨Z531,Z6390,Z531,Z531⟩,⟨(R u93 Z1534 93),(R (R Z7425 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2942,(R Z4961 u48 48)⟩,⟨⟨Z883,Z6564,Z883,Z883⟩,⟨Z1820,Z7528,Z1820,Z1820⟩,Z3325,(R (R Z5513 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5664 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z6610,Z979,Z979⟩,⟨Z1848,(R Z7636 u108 108),Z1848,Z1848⟩,Z3488⟩,⟨⟨Z178,Z6068,Z178,Z178⟩,⟨Z1201,(R (R Z6917 u16 16) u80 80),Z1201,Z1201⟩,(R u109 Z2326 109),Z3854⟩,⟨⟨Z366,Z6258,Z366,Z366⟩,⟨Z1419,(R (R Z7297 u16 16) u80 80),Z1419,Z1419⟩,(R u113 Z2617 113),(R (R (R Z4590 u38 38) u39 39) u103 103)⟩,⟨⟨Z564,Z6442,Z564,Z564⟩,⟨(R u93 Z1594 93),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 Z3032 124),(R (R Z5143 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5790 u38 38) u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z6664 u116 116),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R Z1974 u110 110),(R Z7734 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3564⟩,⟨⟨Z247,(R (R Z6110 u16 16) u80 80),Z247,Z247⟩,⟨(R u84 Z1244 84),(R Z6952 u108 108),(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u49 Z2497 49),Z3975⟩,⟨⟨(R Z404 u80 80),(R (R Z6304 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1477 29),(R Z7364 u116 116),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 Z2773 120),(R Z4753 u14 14)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6484,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7480 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u109 (R u93 Z3150 93) 109),(R Z5253 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5974,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1119,Z6766,Z1119,Z1119⟩,(R u109 Z2116 109),Z3632⟩,⟨⟨Z295,Z6156,Z295,Z295⟩,⟨Z1322,(R (R Z7073 u16 16) u80 80),Z1322,Z1322⟩,(R u49 Z2524 49),(R (R Z4154 u14 14) u38 38)⟩,⟨⟨Z501,(R (R Z6344 u16 16) u80 80),Z501,Z501⟩,⟨(R u93 Z1499 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u120 Z2876 120),(R Z4844 u48 48)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6538,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1763,(R Z7511 u64 64),Z1763,Z1763⟩,(R u124 Z3296 124),Z5433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6022,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,Z6820,Z1158,Z1158⟩,Z2235,Z3765⟩,⟨⟨Z340,(R Z6208 u108 108),Z340,Z340⟩,⟨Z1380,(R (R Z7189 u16 16) u80 80),Z1380,Z1380⟩,Z2575,Z4370⟩,⟨⟨Z542,Z6410,Z542,Z542⟩,⟨(R u29 Z1556 29),(R (R Z7430 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u124 Z2986 124),Z4992⟩,⟨⟨(R u84 Z921 84),Z6572,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1824,(R Z7533 u116 116),Z1824,Z1824⟩,Z3352,(R (R Z5534 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5701 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),Z6624,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1867 u116 116),(R Z7645 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3496⟩,⟨⟨(R u84 Z183 84),(R Z6078 u116 116),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1215,(R (R Z6934 u16 16) u80 80),Z1215,Z1215⟩,(R u109 Z2412 109),Z3866⟩,⟨⟨(R Z375 u16 16),(R Z6270 u116 116),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u124 Z1443 124),Z7307,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4601 u38 38) u48 48)⟩,⟨⟨Z573,Z6456,Z573,Z573⟩,⟨(R Z1628 u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z3044,(R (R Z5178 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5810 u38 38) u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z6678,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),(R Z7769 u108 108),(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56),(R (R (R (R Z2051 u38 38) u39 39) u48 48) u56 56)⟩,Z3581⟩,⟨⟨Z275,Z6122,Z275,Z275⟩,⟨(R u29 Z1255 29),Z6956,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2508 113),Z3994⟩,⟨⟨(R u65 Z434 65),(R (R Z6314 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2809 u56 56),Z4774⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6496,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1733 u38 38) u42 42),Z7491,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5278 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5988,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,(R (R Z6781 u16 16) u80 80),Z1138,Z1138⟩,Z2182,Z3641⟩,⟨⟨Z299,Z6178,Z299,Z299⟩,⟨Z1348,(R (R Z7078 u16 16) u80 80),Z1348,Z1348⟩,(R u49 Z2528 49),Z4194⟩,⟨⟨Z506,Z6358,Z506,Z506⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u120 Z2886 120),Z4862⟩,⟨⟨(R Z773 u80 80),(R Z6546 u116 116),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1799,(R Z7516 u116 116),Z1799,Z1799⟩,(R u124 (R u120 Z3308 120) 124),(R Z5459 u48 48)⟩⟩,⟨⟨⟨Z141,Z6036,Z141,Z141⟩,⟨Z1167,Z6840,Z1167,Z1167⟩,(R Z2239 u108 108),Z3794⟩,⟨⟨(R Z349 u103 103),Z6220,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1394,(R (R Z7197 u16 16) u80 80),Z1394,Z1394⟩,(R u49 Z2579 49),Z4426⟩,⟨⟨Z547,Z6418,Z547,Z547⟩,⟨(R u29 Z1566 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2999,(R (R Z5013 u39 39) u103 103)⟩,⟨⟨Z927,(R Z6580 u116 116),Z927,Z927⟩,⟨Z1828,(R Z7538 u64 64),Z1828,Z1828⟩,Z3375,(R (R (R Z5559 u39 39) u42 42) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5593 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z960 u20 20),Z6592,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,(R Z7555 u116 116),Z1833,Z1833⟩,Z3427⟩,⟨⟨(R Z164 u20 20),Z6050,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1193,(R Z6850 u116 116),Z1193,Z1193⟩,(R u109 Z2319 109),Z3811⟩,⟨⟨Z354,Z6242,Z354,Z354⟩,⟨Z1409,Z7206,Z1409,Z1409⟩,(R u49 Z2590 49),(R Z4518 u38 38)⟩,⟨⟨Z556,(R Z6428 u116 116),Z556,Z556⟩,⟨(R u93 Z1581 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z3018,(R Z5042 u48 48)⟩⟩,⟨⟨⟨Z35,(R Z5746 u48 48),Z35,Z35⟩,⟨(R u84 Z1029 84),(R Z6640 u108 108),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1906 109),(R Z7659 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3505⟩,⟨⟨Z189,Z6092,Z189,Z189⟩,⟨(R u84 Z1233 84),(R (R (R Z6939 u16 16) u80 80) u108 108),(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R (R Z2482 u108 108) u110 110),Z3880⟩,⟨⟨Z386,Z6288,Z386,Z386⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z7313 u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,Z2734,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨Z581,(R Z6468 u108 108),Z581,Z581⟩,⟨(R Z1655 u80 80),(R (R Z7465 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u124 Z3091 124),(R Z5217 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5958,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R (R Z6716 u16 16) u80 80),Z1102,Z1102⟩,(R u120 Z2072 120),Z3595⟩,⟨⟨Z286,Z6138,Z286,Z286⟩,⟨(R u93 Z1293 93),Z7054,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2514 113),Z4046⟩,⟨⟨Z486,(R (R (R Z6326 u16 16) u80 80) u116 116),Z486,Z486⟩,⟨(R u93 Z1491 93),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u120 Z2820 120),Z4814⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6516,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1752,Z7499,Z1752,Z1752⟩,Z3255,(R (R Z5291 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5998,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1145,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1145,Z1145⟩,Z2197,Z3649⟩,⟨⟨(R Z323 u39 39),Z6194,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1356,Z7085,Z1356,Z1356⟩,(R u113 Z2553 113),Z4314⟩,⟨⟨Z519,(R Z6378 u116 116),Z519,Z519⟩,⟨(R u93 Z1529 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u49 Z2895 49),(R (R (R Z4878 u39 39) u48 48) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6558,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1817 u103 103),Z7522,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3319,(R (R (R Z5483 u39 39) u48 48) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5627 u39 39) u48 48) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R Z6602 u108 108),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1837,(R Z7560 u64 64),Z1837,Z1837⟩,Z3463⟩,⟨⟨(R u84 Z173 84),Z6062,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1198,(R (R Z6886 u16 16) u80 80),Z1198,Z1198⟩,(R u109 Z2323 109),Z3825⟩,⟨⟨Z360,Z6252,Z360,Z360⟩,⟨Z1413,(R (R Z7294 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2614 113),(R (R Z4558 u39 39) u103 103)⟩,⟨⟨Z561,Z6436,Z561,Z561⟩,⟨(R u93 Z1591 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z3029 124),(R (R Z5093 u14 14) u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5762 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z6658 u116 116),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1966,(R Z7699 u116 116),Z1966,Z1966⟩,Z3546⟩,⟨⟨(R u65 Z227 65),Z6104,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1238 84),Z6948,(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R (R (R Z2487 u80 80) u108 108) u110 110),Z3886⟩,⟨⟨(R Z401 u80 80),(R (R Z6298 u16 16) u80 80),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z7336 u108 108),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u120 Z2763 120),Z4741⟩,⟨⟨Z593,Z6476,Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R (R Z3103 u108 108) u116 116) 124),(R (R Z5239 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5968,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1112,(R Z6741 u108 108),Z1112,Z1112⟩,(R Z2078 u103 103),Z3616⟩,⟨⟨Z291,(R Z6148 u116 116),Z291,Z291⟩,⟨Z1310,(R (R Z7070 u16 16) u80 80),Z1310,Z1310⟩,(R u113 Z2521 113),(R Z4134 u14 14)⟩,⟨⟨Z496,(R (R Z6334 u16 16) u80 80),Z496,Z496⟩,⟨(R u93 Z1496 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u120 Z2868 120),(R Z4821 u48 48)⟩,⟨⟨Z724,Z6528,Z724,Z724⟩,⟨Z1760,(R Z7505 u108 108),Z1760,Z1760⟩,Z3261,(R Z5422 u38 38)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6010,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R (R Z6790 u16 16) u80 80),Z1151,Z1151⟩,Z2229,Z3729⟩,⟨⟨Z331,Z6202,Z331,Z331⟩,⟨Z1368,Z7093,Z1368,Z1368⟩,(R u113 Z2557 113),(R Z4336 u38 38)⟩,⟨⟨Z536,Z6402,Z536,Z536⟩,⟨Z1553,(R (R Z7426 u16 16) u80 80),Z1553,Z1553⟩,Z2946,Z4969⟩,⟨⟨(R Z906 u20 20),(R Z6566 u64 64),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1821,Z7529,Z1821,Z1821⟩,Z3328,(R Z5516 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5675 u38 38) u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,Z6614,Z980,Z980⟩,⟨Z1851,(R Z7637 u116 116),Z1851,Z1851⟩,Z3489⟩,⟨⟨(R u84 Z179 84),Z6070,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1203,(R Z6925 u108 108),Z1203,Z1203⟩,(R (R u109 Z2328 109) u110 110),Z3855⟩,⟨⟨Z369,Z6260,Z369,Z369⟩,⟨Z1425,(R (R Z7298 u16 16) u80 80),Z1425,Z1425⟩,(R Z2626 u116 116),(R (R (R Z4591 u38 38) u39 39) u103 103)⟩,⟨⟨Z565,Z6444,Z565,Z565⟩,⟨(R u93 Z1595 93),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u124 Z3033 124),(R (R (R Z5149 u14 14) u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5791 u38 38) u39 39) u48 48) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,(R Z6666 u116 116),Z1042,Z1042⟩,⟨(R Z1975 u110 110),(R Z7741 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3572⟩,⟨⟨Z259,Z6114,Z259,Z259⟩,⟨(R u120 (R u84 Z1245 84) 120),(R Z6953 u116 116),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,(R u49 Z2505 49),(R Z3978 u14 14)⟩,⟨⟨(R Z405 u80 80),(R (R Z6308 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7377 u108 108) u116 116),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u120 Z2776 120),Z4769⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6486,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7481 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5978,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z6770,Z1133,Z1133⟩,(R u109 Z2122 109),Z3633⟩,⟨⟨Z296,Z6158,Z296,Z296⟩,⟨Z1327,(R (R Z7074 u16 16) u80 80),Z1327,Z1327⟩,(R u49 Z2525 49),(R (R Z4156 u14 14) u38 38)⟩,⟨⟨Z502,(R (R (R Z6346 u16 16) u64 64) u80 80),Z502,Z502⟩,⟨Z1500,(R (R Z7414 u16 16) u80 80),Z1500,Z1500⟩,(R u120 Z2880 120),(R Z4854 u48 48)⟩,⟨⟨Z768,Z6540,Z768,Z768⟩,⟨Z1765,Z7512,Z1765,Z1765⟩,(R u120 Z3298 120),(R Z5438 u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6024,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R Z6823 u116 116),Z1160,Z1160⟩,(R Z2236 u108 108),Z3767⟩,⟨⟨Z343,(R Z6212 u116 116),Z343,Z343⟩,⟨Z1381,(R (R Z7191 u16 16) u80 80),Z1381,Z1381⟩,(R u49 Z2576 49),Z4378⟩,⟨⟨Z543,Z6412,Z543,Z543⟩,⟨(R u29 Z1557 29),(R (R Z7431 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 Z2987 124),Z4996⟩,⟨⟨(R u84 Z922 84),(R Z6574 u108 108),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1825,Z7534,Z1825,Z1825⟩,Z3353,(R Z5537 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5709 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),(R (R Z6630 u108 108) u116 116),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7646 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3498⟩,⟨⟨(R u84 Z184 84),Z6082,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z6935 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u109 Z2420 109),Z3868⟩,⟨⟨(R Z378 u16 16),(R Z6272 u116 116),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1444 84),Z7308,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z4629 u39 39) u48 48) u103 103)⟩,⟨⟨Z574,Z6458,Z574,Z574⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z3051,(R (R Z5186 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5818 u39 39) u42 42) u48 48) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z6680,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R Z7770 u116 116),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,Z3582⟩,⟨⟨Z281,Z6130,Z281,Z281⟩,⟨(R u93 Z1281 93),Z6957,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2509 113),(R Z4016 u38 38)⟩,⟨⟨(R u65 Z446 65),(R (R Z6316 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),(R (R Z7401 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2810 u39 39) u56 56),(R (R Z4776 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6498,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1735 u38 38),Z7492,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5280 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5990,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R (R Z6782 u16 16) u80 80),Z1140,Z1140⟩,(R (R Z2183 u108 108) u110 110),Z3642⟩,⟨⟨Z300,Z6182,Z300,Z300⟩,⟨Z1352,(R (R Z7079 u16 16) u80 80),Z1352,Z1352⟩,(R u49 Z2529 49),Z4202⟩,⟨⟨Z507,Z6362,Z507,Z507⟩,⟨(R u29 Z1505 29),(R (R Z7418 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u120 (R Z2888 u116 116) 120),(R (R (R Z4868 u38 38) u39 39) u103 103)⟩,⟨⟨(R Z774 u80 80),(R Z6548 u116 116),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1812 u103 103),Z7517,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u124 Z3309 124),(R Z5464 u38 38)⟩⟩,⟨⟨⟨Z146,Z6038,Z146,Z146⟩,⟨Z1180,(R Z6841 u108 108),Z1180,Z1180⟩,(R Z2240 u108 108),Z3795⟩,⟨⟨(R Z350 u103 103),Z6228,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1395,(R (R Z7199 u16 16) u80 80),Z1395,Z1395⟩,(R u49 Z2586 49),(R Z4434 u38 38)⟩,⟨⟨Z548,Z6420,Z548,Z548⟩,⟨(R u29 Z1567 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z3011,(R (R (R Z5021 u38 38) u39 39) u103 103)⟩,⟨⟨Z934,Z6582,Z934,Z934⟩,⟨Z1829,(R (R Z7546 u108 108) u116 116),Z1829,Z1829⟩,Z3382,(R (R Z5560 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18976 ok18976)
