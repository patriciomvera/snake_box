import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s41231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153056760913527000) (lf 17181139024) (lf 57349)) (node (lf 319523) (lf 918841536031588368) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 9371810759746200797200) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 8265006136212335362102) (lf 14832803997) (lf 14832803997))) (node (node (lf 11208417415) (lf 3449251) (lf 7231862344203410636812) (lf 11208417415)) (node (lf 3154468875) (lf 92369916755996) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964805) (lf 123156980039726) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 738667307118845964) (lf 7852597349) (lf 7852597349))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 1153022669609173012) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 918841537910636588) (lf 12282405043) (lf 12282405043)) (node (lf 16040681615) (lf 9371846795140289593372) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 1130534358286712852) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3309923) (lf 9076843009546522525732) (lf 1237015)) (node (lf 35737953558581) (lf 1135023667417153620) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068439) (lf 918844286421270600) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727329415221) (lf 1107976778201088038) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1138823) (lf 14020088513050138345532) (lf 1108013062084804712) (lf 1138823)) (node (lf 125906229469349) (lf 10603749406) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 116558702215196) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 7896161336625625464904) (lf 1827031) (lf 1827031))) (node (node (lf 110512261177481) (lf 3326223) (lf 972854491232206860) (lf 110512261177481)) (node (lf 7315234853) (lf 1134992876326379548) (lf 7315234853) (lf 7315234853)) (node (lf 48933703852041) (lf 117659958689846) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 1130531059214909452) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3162439) (lf 1153022669743390742) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 1144021519413788718) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 7379472335485979164702) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 1071941933532561430) (lf 16980484269) (lf 16980484269))) (node (node (lf 963870386419851410) (lf 3178869) (lf 1153029269094957112) (lf 963870386419851410)) (node (lf 499739) (lf 94567664025616) (lf 499739) (lf 499739)) (node (lf 119311441764553) (lf 7379481350381815316524) (lf 119311441764553) (lf 119311441764553)) (node (lf 134705544077493) (lf 1107986673805738040) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 5239505895649074839560) (lf 2483134469)) (node (lf 100617059377319) (lf 12214255651) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 138549069316126) (lf 1663171) (lf 1663171)) (node (lf 17248821471) (lf 698140414741495816) (lf 17248821471) (lf 17248821471))) (node (node (lf 24740957888523) (lf 3408159) (lf 9076536752677232869390) (lf 24740957888523)) (node (lf 3154468903) (lf 954870333990141982) (lf 3154468903) (lf 3154468903)) (node (lf 12175328511995280900106) (lf 139651399532616) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577798375) (lf 1130504671069667342) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 3375445) (lf 7969822192339821985828) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 1135014321366990912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 819749701456150572) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 90170356006948) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312397) (lf 3375485) (lf 1062957271447371844) (lf 10537312397)) (node (lf 1466523) (lf 6420178585559972954128) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 8265060173910305767468) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 1130537660042870852) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1105927) (lf 2105569) (lf 74772159971336) (lf 1105927)) (node (lf 128104447402149) (lf 14227767363) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 100067101294636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1062934733338279944) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3326247) (lf 6124994653782087483412) (lf 112710479126669)) (node (lf 131403384938639) (lf 109962438402120) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 6346391615862070296604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 738675560972320788) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190509587) (lf 3440987) (lf 1098968476817080356) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 954875284275494988) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 900818892795478068) (lf 1761367) (lf 1761367)) (node (lf 15973843176) (lf 828753601303609382) (lf 15973843176) (lf 15973843176))) (node (node (lf 12953313437) (lf 702640711203520528) (lf 1062977062656868422) (lf 12953313437)) (node (lf 8389107741) (lf 7822203192758487072784) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 9371810776238875213870) (lf 6510321749) (lf 6510321749)) (node (lf 17249001705) (lf 134150821412934) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 155655) (lf 1153056760108089528) (lf 1062968269717995608) (lf 155655)) (node (lf 1368227) (lf 963877532305375248) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 9298113855443775946768) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 9371954895824997842998) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 1188959098322862084) (lf 3178761) (lf 8560027917512914272268) (lf 1188959098322862084)) (node (lf 11611234443) (lf 878297595318222876) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 105565196386356) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 747682759690207244) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879765196806) (lf 3375425) (lf 140747421122580) (lf 9961448981879765196806)) (node (lf 16308953267) (lf 1144008874291871788) (lf 16308953267) (lf 16308953267)) (node (lf 15973564558) (lf 9298113862040845713436) (lf 15973564558) (lf 15973564558)) (node (lf 68726792429613) (lf 738675561106538518) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10256632915856606773254) (lf 3228009) (lf 1153022670817132582) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 1008923977362178134) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270019068054) (lf 1135017068535447624) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13724904574675183108148) (lf 101165472202808) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1204363) (lf 9445872513900345000124) (lf 1099008061853302892) (lf 1204363)) (node (lf 125906229436549) (lf 1597608) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 139648446742556) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 9372081006510169096264) (lf 1826975) (lf 1826975))) (node (node (lf 900812293645844612) (lf 3162391) (lf 6051207674188580175886) (lf 900812293645844612)) (node (lf 90673421238057828838834188) (lf 92369916772382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502109321) (lf 109964048269376) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 1130534357749841932) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3293511) (lf 747687702794911780) (lf 1187857)) (node (lf 101716973740197) (lf 900819991971561526) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 7379481342685233922078) (lf 16309215443) (lf 16309215443)) (node (lf 130307497500845) (lf 140754333909014) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 237595) (lf 3309941) (lf 972878680488017976) (lf 237595)) (node (lf 417835) (lf 105562780467216) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 7379508371979579588652) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260727) (lf 107762541969476) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4630814725) (lf 2105599) (lf 7969633025762309292040) (lf 4630814725)) (node (lf 127005875314855) (lf 12885426211) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 12080971828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942040) (lf 1130494775062216712) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3522847) (lf 1153012773601722382) (lf 42334217805837)) (node (lf 3154436111) (lf 1134993975838007326) (lf 3154436111) (lf 3154436111)) (node (lf 1925323) (lf 138552156323916) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 137998239318030) (lf 16577781927) (lf 16577781927))) (node (node (lf 79724123619464) (lf 3539285) (lf 1153022670682914852) (lf 79724123619464)) (node (lf 31339772796967) (lf 918844288233209928) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 963864889532268588) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718443) (lf 1044925280483049499) (lf 17114718443) (lf 17114718443))) (node (node (lf 8117414155484147122316) (lf 3473789) (lf 8560262135479863541828) (lf 8117414155484147122316)) (node (lf 2056347) (lf 9371657637358869921808) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 9372080991117006307372) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 140750642700356) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 3162371) (lf 972852292208951304) (lf 4764803079)) (node (lf 101716168319113) (lf 15033172003) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 116559775957036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1098963530357309448) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835717) (lf 3244337) (lf 6125057704176870785044) (lf 112711552835717)) (node (lf 1071961176664260750) (lf 117660831776854) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114897932) (lf 7527046286976412385308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241449) (lf 828747553519894548) (lf 15638241449) (lf 15638241449))) (node (node (lf 10182981059645083369476) (lf 3318163) (lf 1044925280483409956) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 1008918473160097859) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 1135006073419169844) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 91269867552806) (lf 1990771) (lf 1990771))) (node (node (lf 15101075615) (lf 92369916657680) (lf 140753863868486) (lf 15101075615)) (node (lf 16980123837) (lf 6715425569931664982032) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 9371864819434403758126) (lf 6241820749) (lf 6241820749)) (node (lf 16577798329) (lf 17181139014) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 286739) (lf 1040507) (lf 1130538760896692312) (lf 286739)) (node (lf 10773132750418740527108) (lf 1135014318145765392) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 11275567132) (lf 12953575599) (lf 12953575599)) (node (lf 6510338079) (lf 9298077853035035983936) (lf 6510338079) (lf 6510338079))) (node (node (lf 1188989885118226438) (lf 3326217) (lf 8707691942095406694412) (lf 1188989885118226438)) (node (lf 8633859947400709554314) (lf 900805692213190684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 117659824472116) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1130511268005314572) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 3522881) (lf 738672806958759958) (lf 9731956871)) (node (lf 31339638579221) (lf 900827139535339566) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395977) (lf 9372080982320913285148) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726093) (lf 1130504671606538262) (lf 15906726093) (lf 15906726093))) (node (node (lf 118208171532435) (lf 3244397) (lf 972868784883286054) (lf 118208171532435)) (node (lf 12953526455) (lf 1135030262339436640) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 1144026466813460556) (lf 53332287348821) (lf 53332287348821)) (node (lf 134706483601589) (lf 1044936279022436408) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1597587) (lf 14093884496544902529086) (lf 140754334613612) (lf 1597587)) (node (lf 8412526037914533249156) (lf 11677319203) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559293) (lf 98966650126366) (lf 17248559293) (lf 17248559293)) (node (lf 53332555800657) (lf 9372081013107238862932) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 5033271307) (lf 3326231) (lf 6789140487533087719438) (lf 5033271307)) (node (lf 130303739076749) (lf 878297595452440606) (lf 130303739076749) (lf 130303739076749)) (node (lf 118760746287240) (lf 123158187999296) (lf 118760746287240) (lf 118760746287240)) (node (lf 7047274535) (lf 140754333827084) (lf 7047274535) (lf 7047274535))) (node (node (lf 1140973577) (lf 3244363) (lf 8707610890496253411364) (lf 1140973577)) (node (lf 101716973625493) (lf 1008906383028650038) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 9298059819944828796958) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 1130504672546062372) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1269907) (lf 3228023) (lf 9076897063737167347768) (lf 1269907)) (node (lf 1548459) (lf 117657408552976) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 7379562415175108132908) (lf 15101272265) (lf 15101272265)) (node (lf 69826975031351) (lf 972885282054144068) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221568645) (lf 17249067201) (lf 738665111048454152) (lf 13221568645)) (node (lf 127005875298439) (lf 13423108168) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 13691584588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 85221278531592) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 3260709) (lf 1153029266276384782) (lf 95117487743115)) (node (lf 61026049810471) (lf 1144021518340046878) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162635) (lf 138552693194836) (lf 59928820162635) (lf 59928820162635)) (node (lf 1621353597059760200) (lf 1130531059349127182) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3422740499) (lf 3539287) (lf 8560172045895129923620) (lf 3422740499)) (node (lf 31339772698647) (lf 963880277192015939) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 819750800967778350) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773452463) (lf 1062939682415673380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86441664369572064459407374) (lf 3383707) (lf 1153049061109858372) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 918826692624613392) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 7896026214343152943150) (lf 1826971) (lf 1826971)) (node (lf 140204310323415) (lf 118757658394694) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2617434119) (lf 3227907) (lf 1153040260990173192) (lf 2617434119)) (node (lf 828755251310133384) (lf 16912769148) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8412670172895966150788) (lf 139649520484396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 140747891343368) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 8560027921910960783380) (lf 7527046280383705464964)) (node (lf 4362461201) (lf 139651064332414) (lf 4362461201) (lf 4362461201)) (node (lf 121509793800333) (lf 9371729701549977747484) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638012073) (lf 85222083837972) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516339626117) (lf 3473761) (lf 1107975676206120996) (lf 99516339626117)) (node (lf 135801968320663) (lf 1135019269370642508) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 963870387090407478) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577896691) (lf 1130522264866586662) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075601) (lf 878296495001272336) (lf 140751984590928) (lf 15101075601)) (node (lf 12684992669) (lf 7379517363785671557136) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 9372080992216517935150) (lf 6241755165) (lf 6241755165)) (node (lf 17248985273) (lf 138003205521488) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 1071984265065775208) (lf 1138821)) (node (lf 99517413531813) (lf 10940022812) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 100066027552796) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 9298167925027583557696) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261111943) (lf 3162383) (lf 1153029266142167052) (lf 110512261111943)) (node (lf 7315234859) (lf 918841536836894748) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745221) (lf 105565330604086) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 137998105182220) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3227973) (lf 9002749780780306956310) (lf 96217938911371)) (node (lf 31339638464533) (lf 1008901984982138926) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513254010118275088) (lf 900812295054622750) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16980484325) (lf 137998776270870) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782210711) (lf 3285391) (lf 140748629082150) (lf 118209782210711)) (node (lf 12416622761) (lf 1144052856904466556) (lf 12416622761) (lf 12416622761)) (node (lf 1549291054346977364) (lf 1144031964371599446) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16443547861) (lf 1071957876786708536) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 9445881521099734106334) (lf 140753864188020) (lf 1409359877)) (node (lf 10847144912193109418018) (lf 12080021539) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 581699) (lf 112160789856286) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1130480481410842632) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3473693) (lf 7969732108252646506510) (lf 11476770955)) (node (lf 1062952877763674252) (lf 900806791725080606) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 116561655005256) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798663) (lf 738675560569667598) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3539277) (lf 1153012775078117412) (lf 44531361882121)) (node (lf 134702322458773) (lf 954868679756505152) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 9298122870339612098590) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958123) (lf 90170355925028) (lf 1958123) (lf 1958123))) (node (node (lf 10478164980977407000588) (lf 3342711) (lf 1044942872669372484) (lf 10478164980977407000588)) (node (lf 1564843) (lf 6420169578360718196752) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 8265042159511796252716) (lf 778323) (lf 778323)) (node (lf 13798732086115580952630) (lf 1062957274601717828) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 11074183301) (lf 17249050817) (lf 882780299124572168) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 13690830915) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 16912810108) (lf 112713432342661) (lf 112713432342661)) (node (lf 876611) (lf 972862740790706184) (lf 876611) (lf 876611))) (node (node (lf 86321394720901) (lf 3211559) (lf 972855590743834638) (lf 86321394720901)) (node (lf 131403384971431) (lf 98967322124340) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 139652339056726) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908967) (lf 1130538755930636302) (lf 1908967) (lf 1908967))) (node (node (lf 14161207443) (lf 3293529) (lf 972867685371658276) (lf 14161207443)) (node (lf 65424633159703) (lf 1144024264971190339) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 1135002774884286510) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248936169) (lf 1130537657895387172) (lf 17248936169) (lf 17248936169))) (node (node (lf 12819095695) (lf 3539327) (lf 135247849717830) (lf 12819095695)) (node (lf 4094074909) (lf 8264916043329066860560) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 7527136368864564609070) (lf 2056395) (lf 2056395)) (node (lf 17249001717) (lf 129752774836294) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 6051198665889813790732) (lf 10134560903)) (node (lf 1044936279962468488) (lf 17046986878) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821732469624815622) (lf 109962840309806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 698139315498287116) (lf 1990819) (lf 1990819))) (node (node (lf 1171471) (lf 3211577) (lf 9002758786880050085908) (lf 1171471)) (node (lf 167130062749712) (lf 878307491996762156) (lf 167130062749712) (lf 167130062749712)) (node (lf 1062962225558880396) (lf 8265006121918684200988) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040960235) (lf 1044920335634071572) (lf 16040960235) (lf 16040960235))) (node (node (lf 954848892909928580) (lf 3162467) (lf 1153040262869221412) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 963886874261880899) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 918839888374759488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 1130533259983028262) (lf 16309182643) (lf 16309182643))) (node (node (lf 1008911880251736208) (lf 878307490117713936) (lf 1153052360986968152) (lf 1008911880251736208)) (node (lf 1564735) (lf 7527136352371890192400) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 7527172400960118521908) (lf 16980386013) (lf 16980386013)) (node (lf 17248887001) (lf 138004547862608) (lf 17248887001) (lf 17248887001)))))) (node (node (node (node (node (lf 155653) (lf 1153056760913526968) (lf 17181925456) (lf 155653)) (node (lf 352291) (lf 954842291477438480) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 7527172381168909221904) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 7822320307239519846454) (lf 16980353229) (lf 16980353229))) (node (node (lf 747680011046158471) (lf 3514795) (lf 738667309400621068) (lf 747680011046158471)) (node (lf 7181033515) (lf 107213659275292) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 738675560435449868) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961376916589078724614) (lf 3506491) (lf 882786895523250196) (lf 9961376916589078724614)) (node (lf 12148170899) (lf 954857689941966892) (lf 12148170899) (lf 12148170899)) (node (lf 16040845455) (lf 7822338307344378200092) (lf 16040845455) (lf 16040845455)) (node (lf 68726792478797) (lf 1130537656821645332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 47830836371475) (lf 3342691) (lf 1153049058962374692) (lf 47830836371475)) (node (lf 171527639580724) (lf 1144030862041055299) (lf 171527639580724) (lf 171527639580724)) (node (lf 1108007568621101266) (lf 954873083440300104) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329300533) (lf 1130538757541249062) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 1130538761970434152) (lf 1204359)) (node (lf 125905424130181) (lf 13087522846) (lf 125905424130181) (lf 125905424130181)) (node (lf 9371810785588483047582) (lf 117658213859356) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587351) (lf 9298113886230101524552) (lf 17114587351) (lf 17114587351))) (node (node (lf 756683911430455428) (lf 3457297) (lf 1153040261258608652) (lf 756683911430455428)) (node (lf 4094009357) (lf 1135014318951071772) (lf 4094009357) (lf 4094009357)) (node (lf 57729796874249) (lf 123157516910646) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1062934733606715404) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3211591) (lf 140747555340310) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 819754099167117364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 7527046288075924013086) (lf 14430150867) (lf 14430150867)) (node (lf 15906480301) (lf 1130534358420930582) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870385950048390) (lf 3195253) (lf 101160439038008) (lf 963870385950048390)) (node (lf 1007677) (lf 95667175669776) (lf 1007677) (lf 1007677)) (node (lf 14564384981) (lf 7527055302971760164908) (lf 14564384981) (lf 14564384981)) (node (lf 9298262528114529304756) (lf 1130538758749208632) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630618117) (lf 17249067261) (lf 630578719991365640) (lf 4630618117)) (node (lf 96218610196615) (lf 12215148598) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728707) (lf 139648580960286) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 738675560167014408) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957921293) (lf 3440927) (lf 1153011674090078222) (lf 24740957921293)) (node (lf 3154468879) (lf 963857187447791646) (lf 3154468879) (lf 3154468879)) (node (lf 1679563) (lf 116561923440716) (lf 1679563) (lf 1679563)) (node (lf 15638257831) (lf 882790748645785614) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956877) (lf 3391829) (lf 8560118002699601379364) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 1144021520621748288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 864785697729937452) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089199) (lf 90168208523300) (lf 2089199) (lf 2089199))) (node (node (lf 14832345237) (lf 3391869) (lf 1098986069003206724) (lf 14832345237)) (node (lf 2056371) (lf 6641539514444890226704) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 9371864818334892130348) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 1130538759554515012) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1006706695) (lf 2105537) (lf 972852292208869384) (lf 1006706695)) (node (lf 101716168335497) (lf 14228676692) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111747289221) (lf 105564659515436) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 1130533257969762312) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3326251) (lf 6789077440436839301140) (lf 112711552868493)) (node (lf 855780147877691534) (lf 109964250382408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827885064449117683724) (lf 8264852999531353325596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1908965) (lf 1130493676355878932) (lf 1908965) (lf 1908965))) (node (node (lf 46732801122323) (lf 3473755) (lf 1107975676206039076) (lf 46732801122323)) (node (lf 101717107957927) (lf 963882476215304259) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254355) (lf 918833291304992820) (lf 65426915254355) (lf 65426915254355)) (node (lf 17181819116) (lf 1130504672680280102) (lf 17181819116) (lf 17181819116))) (node (node (lf 15100797085) (lf 878287698908119056) (lf 1071984262045827142) (lf 15100797085)) (node (lf 12953559221) (lf 8264925050528321617936) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 7527172397661583638574) (lf 6510321741) (lf 6510321741)) (node (lf 17249001689) (lf 138005084799046) (lf 17249001689) (lf 17249001689))))) (node (node (node (node (lf 548871) (lf 1153055660596461752) (lf 1130533263338471512) (lf 548871)) (node (lf 1400995) (lf 1008895936393117712) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 9371900831738748370960) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 7822320312737077985344) (lf 1826911) (lf 1826911))) (node (node (lf 9740205138888510980100) (lf 3211529) (lf 9076536751577721241612) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 878300893853155356) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 109963242962996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 828747552983023628) (lf 7315693605) (lf 7315693605))) (node (node (lf 96216999387275) (lf 3408193) (lf 1153040261795479572) (lf 96216999387275)) (node (lf 16308920467) (lf 1144021519279570988) (lf 16308920467) (lf 16308920467)) (node (lf 130856783528078) (lf 9371900838335818137628) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792233005) (lf 1130493676490096662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044238822162438) (lf 3260777) (lf 882796791798988838) (lf 10256777044238822162438)) (node (lf 101717107974313) (lf 1135024762163740739) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568621101206) (lf 1144024267790205000) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16980549875) (lf 138001057890360) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1335435) (lf 9445872513899808129212) (lf 1130537662727225452) (lf 1335435)) (node (lf 6641602578041397330052) (lf 11544059948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575609) (lf 11275583518) (lf 12953575609) (lf 12953575609)) (node (lf 17114587295) (lf 9298113888429124780108) (lf 17114587295) (lf 17114587295))) (node (node (lf 900812294115631238) (lf 3211543) (lf 6789077437138304417806) (lf 900812294115631238)) (node (lf 95119232770189) (lf 774706001822973982) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 112163071557696) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1098963530625744908) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 3342663) (lf 747687703466000420) (lf 9346855575561)) (node (lf 99517816152213) (lf 900827140072210486) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 9371729702649489375262) (lf 14430134419) (lf 14430134419)) (node (lf 139104127393965) (lf 747687708499165220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 253979) (lf 3342709) (lf 140749837041720) (lf 253979)) (node (lf 94905178124558540946620442) (lf 109960827043856) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493385) (lf 7527082324569524437036) (lf 123709622493385) (lf 123709622493385)) (node (lf 65428660084791) (lf 138001863196740) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 9463472261) (lf 17249067233) (lf 7231790284410349322248) (lf 9463472261)) (node (lf 127004935774343) (lf 12886237248) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412128261) (lf 12215189558) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 1130504670667014152) (lf 843877) (lf 843877))) (node (node (lf 81000833945388945089052676) (lf 3178789) (lf 828740402130911246) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1135014319085289502) (lf 7449468967) (lf 7449468967)) (node (lf 1663115) (lf 139651667968076) (lf 1663115) (lf 1663115)) (node (lf 1108016365787996326) (lf 85221681266702) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1204243) (lf 3359063) (lf 882795691616272420) (lf 1204243)) (node (lf 31339772796951) (lf 954873077803057219) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 1008900885806055468) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773485231) (lf 1044925283906158628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302559) (lf 3506557) (lf 9002983993249698086980) (lf 1302559)) (node (lf 9224227824150015983770) (lf 774711504548495376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 7084360467899201519662) (lf 1827027) (lf 1827027)) (node (lf 16577650871) (lf 140754334285892) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1044909887320621064) (lf 1543626759)) (node (lf 128105521160357) (lf 15033720928) (lf 128105521160357) (lf 128105521160357)) (node (lf 7822338331541218279556) (lf 117659287601196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1130537656016338952) (lf 1990887) (lf 1990887))) (node (node (lf 112711552966797) (lf 3195187) (lf 6789140490831622602772) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 123156577935456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886871749) (lf 9297933718055750565916) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908937) (lf 1130504671472320532) (lf 1908937) (lf 1908937))) (node (node (lf 99516339626131) (lf 3375457) (lf 1062939679261327396) (lf 99516339626131)) (node (lf 135802102669463) (lf 1008918479804039244) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 1144013272673927220) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 137999849930790) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953297041) (lf 107213659176976) (lf 1044953867785797712) (lf 12953297041)) (node (lf 12685058221) (lf 7084360451406527102992) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 9298122879135705120814) (lf 8389369941) (lf 8389369941)) (node (lf 16577667257) (lf 17180876870) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 548883) (lf 2072827) (lf 140754334449752) (lf 548883)) (node (lf 10773348927599370608674) (lf 1144003925214478352) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 94568469331996) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 8265096213702441074752) (lf 8523604055) (lf 8523604055))) (node (node (lf 1188989885118226436) (lf 3195149) (lf 1153022669072302092) (lf 1188989885118226436)) (node (lf 1417261) (lf 900805692213452828) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 123157382692916) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 85221546967052) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 3547567) (lf 738672807629848598) (lf 96217938927759)) (node (lf 64325255864371) (lf 918829992434565166) (lf 64325255864371) (lf 64325255864371)) (node (lf 44535388905489) (lf 774711505488019486) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726061) (lf 1130511268676403222) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782145171) (lf 3309933) (lf 1044926379994955814) (lf 118209782145171)) (node (lf 12416639145) (lf 1144037459110920259) (lf 12416639145) (lf 12416639145)) (node (lf 48934106603593) (lf 963886879764824148) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980549861) (lf 1130531062167699512) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902398014) (lf 1108016360619688046) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 11678277678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559289) (lf 100066161770526) (lf 17248559289) (lf 17248559289)) (node (lf 12986944728738600517712) (lf 138004279394331) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885804043) (lf 3375389) (lf 7231862345302922264590) (lf 2885804043)) (node (lf 846771849111306380) (lf 819744752982736926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127556839309448) (lf 138551351017536) (lf 127556839309448) (lf 127556839309448)) (node (lf 7986864231) (lf 1130484879860072462) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898505) (lf 3293515) (lf 8781397866791225835556) (lf 44531361898505)) (node (lf 134702591025317) (lf 1144014371850010678) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610195) (lf 9298077834343338311710) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826438291503) (lf 882795697320525860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1269899) (lf 3252619) (lf 1153055657374416952) (lf 1269899)) (node (lf 1548443) (lf 123154966773776) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638600) (lf 8265006130714777223212) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798732086116386390070) (lf 1130522266879852612) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 10000375941) (lf 141304358772929) (lf 1153012773199069192) (lf 10000375941)) (node (lf 6715398561535624495238) (lf 13422362691) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 14228455508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 137997836664840) (lf 843843) (lf 843843))) (node (node (lf 112709673787531) (lf 3309861) (lf 972855590743752718) (lf 112709673787531)) (node (lf 61026049810447) (lf 94569275613228) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 139652204838996) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621353597059760200) (lf 1062934733740933134) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10134659219) (lf 3178841) (lf 9076680879959936892964) (lf 10134659219)) (node (lf 65424767508519) (lf 963880284506996808) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 864786797241565230) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718383) (lf 1130533259848810532) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671546511) (lf 3408255) (lf 118753162035270) (lf 10671546511)) (node (lf 4362575901) (lf 6420241635954756255760) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 8264961095818015064110) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 138003205521478) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4764917767) (lf 3260675) (lf 1153049057083326472) (lf 4764917767)) (node (lf 1044936279962468516) (lf 16912449603) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736550504451858498) (lf 98967723868206) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 140754333794312) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582794) (lf 3359031) (lf 9076536755975767752724) (lf 7527046286980976582794)) (node (lf 4362444817) (lf 878297596391964716) (lf 4362444817) (lf 4362444817)) (node (lf 130305886822541) (lf 9371756723147742019612) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 137998641971220) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 3490145) (lf 140748494864420) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1144026466477916236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1008906383364194358) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1044926383417786406) (lf 16443662547) (lf 16443662547))) (node (node (lf 105563720745104) (lf 878297594512916496) (lf 140753058463824) (lf 105563720745104)) (node (lf 16980091053) (lf 7822239221555506102288) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 7379517383576880857140) (lf 8389369885) (lf 8389369885)) (node (lf 16443580633) (lf 127553751547984) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1130534363923857512) (lf 1204357)) (node (lf 95119098552453) (lf 10469531676) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 105563585773596) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 9371954901322555981888) (lf 1843423) (lf 1843423))) (node (node (lf 92918464454789) (lf 3211535) (lf 972854491232124940) (lf 92918464454789)) (node (lf 59926403964941) (lf 954848888547205148) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166948361) (lf 109963377180726) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 972862741059141644) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3260741) (lf 9076536757075279380502) (lf 10671480971)) (node (lf 64325255864357) (lf 1135002774548742190) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513262256791060496) (lf 963862689837924382) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 15906676941) (lf 1044920335768289302) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145159) (lf 3309935) (lf 1153040263003439142) (lf 118209782145159)) (node (lf 12953526441) (lf 85771570872336) (lf 12953526441) (lf 12953526441)) (node (lf 1549287205854937160) (lf 1144037461929738336) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16443547829) (lf 1130534360702631992) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 9445881521099734106302) (lf 140754334679156) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 12080930868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 614467) (lf 116558836432926) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 698136016694919176) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476787339) (lf 3490077) (lf 8560027918612425900046) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 900827138461597726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 738668412469018638) (lf 7986798631) (lf 7986798631))) (node (node (lf 5435957261) (lf 3178833) (lf 7231952429390097743908) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 963875879145463872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 9371909846634584522782) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 90168208441380) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606868) (lf 3449251) (lf 140750642266180) (lf 10478164998020038606868)) (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 9298059827641410191404) (lf 778315) (lf 778315)) (node (lf 17114783987) (lf 1130533261996294212) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221666949) (lf 17249050849) (lf 7969876220142187741192) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 13691805772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 17047027838) (lf 125908377215173) (lf 125908377215173)) (node (lf 942147) (lf 1130522262853320712) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 3227943) (lf 140747018469390) (lf 95117487743109)) (node (lf 131403384971407) (lf 100066833752118) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 138553498501216) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 140754333843470) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 3342681) (lf 1044925280483328036) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1144024269602144328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9002984002601856041108) (lf 1144009974139043886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248919785) (lf 1130538757407031332) (lf 17248919785) (lf 17248919785))) (node (node (lf 14966579343) (lf 10939924496) (lf 17180524614) (lf 14966579343)) (node (lf 8389107765) (lf 9371720687753653223440) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 7822284274044454305838) (lf 1663131) (lf 1663131)) (node (lf 16577896681) (lf 138004547862598) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11208302727) (lf 3326211) (lf 6051207673089068548108) (lf 11208302727)) (node (lf 1044936279962452104) (lf 17046683715) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736550504384708614) (lf 112161863598126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204107) (lf 3277113) (lf 9076545763175022510100) (lf 17043571204107)) (node (lf 1466419) (lf 900814494413422636) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464460) (lf 9298023790048298139676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726091) (lf 1130531059751780372) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087519248530) (lf 3195235) (lf 8707908128071660404772) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 963886881576763476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 1008911880922333248) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 1071947981182058534) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123158188507280) (lf 900827137522073616) (lf 123158188507280) (lf 123158188507280)) (node (lf 4362592311) (lf 7822284257551779889168) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 7896107282434980642868) (lf 15101304989) (lf 15101304989)) (node (lf 17248886969) (lf 138004682096720) (lf 17248886969) (lf 17248886969)))))) (node (node (node (node (node (lf 548869) (lf 1153056760913395896) (lf 1044953871208480856) (lf 548869)) (node (lf 417827) (lf 954870333050617872) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 7896125277042280857616) (lf 4228309023) (lf 4228309023)) (node (lf 14832738461) (lf 7896107283534492270646) (lf 14832738461) (lf 14832738461))) (node (node (lf 1122313) (lf 3547567) (lf 738667310071709708) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 774708756574732316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 139649654702126) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 738667312957390860) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448974183116652550) (lf 3522875) (lf 882786896194338836) (lf 9961448974183116652550)) (node (lf 16308936883) (lf 1135001675037114412) (lf 16308936883) (lf 16308936883)) (node (lf 15973728458) (lf 9298077833243826683932) (lf 15973728458) (lf 15973728458)) (node (lf 68726792478765) (lf 1130538756333289492) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47830836371463) (lf 3178857) (lf 9002839861568947552294) (lf 47830836371463)) (node (lf 171528109367350) (lf 1144030866671910996) (lf 171528109367350) (lf 171528109367350)) (node (lf 999917878962176150) (lf 963880282695057480) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 68727329169461) (lf 140754334040102) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335431) (lf 9445872513900345131228) (lf 140754334580840) (lf 1335431)) (node (lf 99517413499013) (lf 1376419) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 123155772080156) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 9371900862525073948744) (lf 14967038111) (lf 14967038111))) (node (node (lf 900799099506311300) (lf 3195157) (lf 6051198666989325418510) (lf 900799099506311300)) (node (lf 7315234829) (lf 1144003926019784732) (lf 7315234829) (lf 7315234829)) (node (lf 57730333745161) (lf 138550679928886) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 1130533258238197772) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3227975) (lf 6789149506826970382372) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 900818892459933748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 7895981169550786134046) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590605) (lf 1130537656955863062) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851398) (lf 3228021) (lf 1044936275599605816) (lf 963870386419851398)) (node (lf 516123) (lf 98965710602256) (lf 516123) (lf 516123)) (node (lf 123709622509769) (lf 8264925065921484406828) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 140749837656120) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 17249067261) (lf 7969624018563054534664) (lf 2483200005)) (node (lf 127005338443943) (lf 12214362166) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613893) (lf 11544100908) (lf 1613893) (lf 1613893)) (node (lf 17248821469) (lf 1130493675550572552) (lf 17248821469) (lf 17248821469))) (node (node (lf 42333143965709) (lf 3473695) (lf 6789149494732342476814) (lf 42333143965709)) (node (lf 7449468971) (lf 963877533244899358) (lf 7449468971) (lf 7449468971)) (node (lf 15772262603) (lf 117661435084876) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1130511268139532302) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956873) (lf 3424597) (lf 8707691955289546227748) (lf 9731956873)) (node (lf 9002857885867424645268) (lf 918844280247222307) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 900814494748966956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718383) (lf 137999715794980) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684861581) (lf 3416479) (lf 1107993268392165444) (lf 12684861581)) (node (lf 1400987) (lf 7822131135164449013776) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 9371900847131911159852) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 140750642249755) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1543577607) (lf 17248821441) (lf 1044909887320539144) (lf 1543577607)) (node (lf 128105521160359) (lf 14362632278) (lf 128105521160359) (lf 128105521160359)) (node (lf 125907840311429) (lf 109962706092076) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 1071941932593037320) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3457325) (lf 9002686729286012026900) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 112163273637964) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947084) (lf 9297870667660967264284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241449) (lf 747682760227078164) (lf 15638241449) (lf 15638241449))) (node (node (lf 29139004465157) (lf 3490139) (lf 140748494782500) (lf 29139004465157)) (node (lf 105015777091751) (lf 963882483530252364) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106587159) (lf 954862088324022324) (lf 48934106587159) (lf 48934106587159)) (node (lf 17181819112) (lf 882796796832153638) (lf 17181819112) (lf 17181819112))) (node (node (lf 12953313425) (lf 711647910458277904) (lf 1108013059601662022) (lf 12953313425)) (node (lf 12953559213) (lf 9297942718657935556624) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 9298059828740921819182) (lf 8389402717) (lf 8389402717)) (node (lf 17249001657) (lf 138005219033158) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 155659) (lf 2056315) (lf 1071975468972752984) (lf 155659)) (node (lf 1466531) (lf 1134996725959720976) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 9372080975723843518480) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 7896107289032050409536) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740205138888510980100) (lf 3260681) (lf 1153011673955860492) (lf 9740205138888510980100)) (node (lf 11745452171) (lf 878301993364799516) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 112162266251316) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1130504670935449612) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956875) (lf 3440961) (lf 6125057705276382412822) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 819750800632234030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15973728398) (lf 9298122869240100470812) (lf 15973728398) (lf 15973728398)) (node (lf 13429720636300764741676) (lf 1130494776001740822) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10256777044239291965446) (lf 3309929) (lf 7969876236634862157862) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 1144031961552699459) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 954875282463555660) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662549) (lf 138001057972280) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 9335178535360133824700) (lf 1108015261108060268) (lf 1597579)) (node (lf 8412526040113757855906) (lf 11543273516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559295) (lf 94568603549726) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 9371900864724097204300) (lf 1843297) (lf 1843297))) (node (node (lf 900812294115631236) (lf 3277079) (lf 1153003977508569102) (lf 900812294115631236)) (node (lf 130303739125925) (lf 878296495940796446) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 116561118134336) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986815079) (lf 1130537656284774412) (lf 7986815079) (lf 7986815079))) (node (node (lf 1140973581) (lf 3162443) (lf 7969741127546529169444) (lf 1140973581)) (node (lf 103916265447589) (lf 918834390481076278) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 8264961087021922041886) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 1130494776941264932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1286299) (lf 3162487) (lf 1153040264211398712) (lf 1286299)) (node (lf 1564861) (lf 112159850332176) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 9371756731943835041836) (lf 15101272277) (lf 15101272277)) (node (lf 69826975162455) (lf 107762542051396) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 10000343173) (lf 17249067201) (lf 666607516339306504) (lf 10000343173)) (node (lf 100617059360903) (lf 12885450816) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943860034904130) (lf 12886278208) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942181) (lf 882790748243132424) (lf 942181) (lf 942181))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 1153022669206519822) (lf 81000834017446539126980612)) (node (lf 4228243471) (lf 1144003926154002462) (lf 4228243471) (lf 4228243471)) (node (lf 1679437) (lf 117661971955796) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 137998239399950) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3408215) (lf 882795692287361060) (lf 1543675923)) (node (lf 65424767508531) (lf 954873085252239432) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311307415701) (lf 1144008874627416108) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040943791) (lf 1044925281758674980) (lf 16040943791) (lf 16040943791))) (node (node (lf 10551960982613777399830) (lf 3539325) (lf 9076770969544670511172) (lf 10551960982613777399830)) (node (lf 1548349) (lf 864783497096069136) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 7084369475098456277038) (lf 1827019) (lf 1827019)) (node (lf 140204310421719) (lf 10402529350) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617368583) (lf 3195139) (lf 140746615816200) (lf 2617368583)) (node (lf 128104447385737) (lf 15033172035) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 123156845821996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1107970729612066824) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 3277107) (lf 738671707447132180) (lf 6346382602072256233604)) (node (lf 4362461229) (lf 138549740724348) (lf 4362461229) (lf 4362461229)) (node (lf 112713566560397) (lf 9371720694350722990108) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908905) (lf 882790749048438804) (lf 1908905) (lf 1908905))) (node (node (lf 117108525670547) (lf 3408225) (lf 1071946878650286116) (lf 117108525670547)) (node (lf 100617327796375) (lf 1135019267223158860) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 864791195288076342) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679219) (lf 91269867634726) (lf 7852679219) (lf 7852679219))) (node (node (lf 15100780689) (lf 774708755769425936) (lf 1098997064119550032) (lf 15100780689)) (node (lf 12685058205) (lf 9371756716550672252944) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 9371909855430677545006) (lf 6241820701) (lf 6241820701)) (node (lf 17248985321) (lf 17181925446) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 1062977065811017832) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 1143993478645571600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 95667980976156) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 8265105220901695832128) (lf 6376054815) (lf 6376054815))) (node (node (lf 92918464454791) (lf 3244301) (lf 882782498147827724) (lf 92918464454791)) (node (lf 3020251173) (lf 900827138327379996) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874309) (lf 138550545711156) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 137998105100300) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671497359) (lf 3178821) (lf 7969732112650693017622) (lf 10671497359)) (node (lf 64324987412517) (lf 918841538044854318) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395921) (lf 783718704742776862) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639725) (lf 85222218055702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985488007) (lf 3211631) (lf 140748629000230) (lf 100615985488007)) (node (lf 106115288703145) (lf 1144052854756982908) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 1135023665605214292) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549845) (lf 1062950677531951160) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1089541) (lf 14093884496544365527102) (lf 140754334629998) (lf 1089541)) (node (lf 1368103) (lf 11677491246) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 105563719991326) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 17181925403) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033287691) (lf 3391773) (lf 738668408912248846) (lf 5033287691)) (node (lf 1062952877763674276) (lf 878301993499017246) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296242312) (lf 139650862661696) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449927751) (lf 1130485979371716622) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435957263) (lf 3391821) (lf 9002758795676143108132) (lf 5435957263)) (node (lf 134702591025301) (lf 900827140743299136) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 9298113863140357341214) (lf 64327135158293) (lf 64327135158293)) (node (lf 1648378493627318318) (lf 1130511269615927332) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1286173) (lf 3277175) (lf 107757508804676) (lf 1286173)) (node (lf 2056381) (lf 138548129792016) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 9371810775139363586092) (lf 778333) (lf 778333)) (node (lf 13798732086116386258998) (lf 1044942876092203076) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 11074117765) (lf 2105597) (lf 1153022668803866632) (lf 11074117765)) (node (lf 8486322024707362447522) (lf 13423370312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 14362673238) (lf 117111747322053) (lf 117111747322053)) (node (lf 843811) (lf 85221278613512) (lf 843811) (lf 843811))) (node (node (lf 95118293049483) (lf 3326245) (lf 1044913185855422478) (lf 95118293049483)) (node (lf 61026049777679) (lf 95668787241006) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710733) (lf 123159664394326) (lf 59928551710733) (lf 59928551710733)) (node (lf 197919140266056) (lf 1071941932995690510) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 14161191059) (lf 3211609) (lf 1153029267752779812) (lf 14161191059)) (node (lf 65424767508503) (lf 1135017065582231619) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406084) (lf 900815594260594734) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040960233) (lf 1130534359360454692) (lf 16040960233) (lf 16040960233))) (node (node (lf 12819095703) (lf 3441023) (lf 127550328799302) (lf 12819095703)) (node (lf 8389140541) (lf 7379472327789397770256) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 9297978763947629002798) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 127553751547974) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 6051171644292049518604) (lf 4765048839)) (node (lf 1044928033423917192) (lf 16913031292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12027664485213765386246) (lf 100067235512366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 698136016963354636) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980775231620) (lf 3424567) (lf 6789149498030877360148) (lf 7527046286980775231620)) (node (lf 167128854790160) (lf 810742501865848876) (lf 167128854790160) (lf 167128854790160)) (node (lf 1062970472097464516) (lf 7084369465202851627036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742795) (lf 137998642053140) (lf 7315742795) (lf 7315742795))) (node (node (lf 117110136348821) (lf 3514795) (lf 8560262117887677497380) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 1144026463994478659) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1144014372185554998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1130531060959739942) (lf 16443662515) (lf 16443662515))) (node (node (lf 123155906789520) (lf 819744752043212816) (lf 140753461166160) (lf 123155906789520)) (node (lf 16980091037) (lf 7896026197850478526480) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 7896026217641687826484) (lf 15101305045) (lf 15101305045)) (node (lf 16443580601) (lf 138004279394384) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347516) (lf 1099005862830047336) (lf 1335429)) (node (lf 125905692598437) (lf 13087506460) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 109961632350236) (lf 12819226783) (lf 12819226783)) (node (lf 17114603743) (lf 7822338331533634011208) (lf 17114603743) (lf 17114603743))) (node (node (lf 110510650499205) (lf 3244303) (lf 1044912086343794700) (lf 110510650499205)) (node (lf 4094009381) (lf 954870333855924252) (lf 4094009381) (lf 4094009381)) (node (lf 57729259970569) (lf 112162400469046) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 1130522263121756172) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3293509) (lf 1153011674626949142) (lf 11745222795)) (node (lf 64325255864341) (lf 1135014320159031342) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791027728) (lf 1134999475678314526) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15906676909) (lf 1130531059885998102) (lf 15906676909) (lf 15906676909))) (node (node (lf 819742003734659206) (lf 3342703) (lf 882806687403638840) (lf 819742003734659206)) (node (lf 864792845495992488) (lf 86871082516496) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1549291054346960968) (lf 1144052855092527228) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16443416757) (lf 1098979474550980664) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630585349) (lf 9445881521099733975230) (lf 140753998405750) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 12080144436) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 680003) (lf 117658348077086) (lf 680003) (lf 680003)) (node (lf 1585320401323098192) (lf 698139315229851656) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7453250302387237781643) (lf 3522845) (lf 8707601871202370748430) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 918823944785068062) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7181279307) (lf 123158724870216) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 1130493675953225742) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957257) (lf 3211601) (lf 828752496087728164) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 1008911876090257472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 9372080983420424912926) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 137999715713060) (lf 17114718439) (lf 17114718439))) (node (node (lf 10478164998020038606860) (lf 3187075) (lf 972885277557784644) (lf 10478164998020038606860)) (node (lf 2056383) (lf 7526974222785304559632) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 9371846803936382615596) (lf 778267) (lf 778267)) (node (lf 16577880279) (lf 1130534361507938372) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221798021) (lf 17249050817) (lf 8560172030501967134728) (lf 13221798021)) (node (lf 101716168335525) (lf 14227767331) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111478853765) (lf 95669054717996) (lf 117111478853765) (lf 117111478853765)) (node (lf 548899) (lf 1044920334828765192) (lf 548899) (lf 548899))) (node (node (lf 112709673787525) (lf 3260711) (lf 1153040261392826382) (lf 112709673787525)) (node (lf 105015105872015) (lf 107215269986368) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 139653010145376) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 698140415546802196) (lf 15638257833) (lf 15638257833))) (node (node (lf 1220629) (lf 3359067) (lf 1062939679261245476) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 954875282128011340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 819754099502661684) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753462198504) (lf 140748495478820) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 8191210140077751713934) (lf 9664225296) (lf 1044953867785797702) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 7379481334988652527632) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 8265006131814288850990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896665) (lf 130852286480454) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 6125057699778824273932) (lf 10134610055)) (node (lf 1400875) (lf 17047249022) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 116559910174766) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 698140415009931276) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3326265) (lf 1153012774004375572) (lf 25840603766799)) (node (lf 3691421747) (lf 900827139401121836) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 7527172387765978988572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1062934734143586324) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087049461892) (lf 3228003) (lf 8781695104366632828964) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 1008922871206674499) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1135012670488936512) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 1130534359494672422) (lf 2007157) (lf 2007157))) (node (node (lf 123158188490896) (lf 918813493921341456) (lf 123158188490896) (lf 123158188490896)) (node (lf 4362592303) (lf 8265006115321614434320) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 9371846808334429126708) (lf 14832804045) (lf 14832804045)) (node (lf 17248755897) (lf 138005084799056) (lf 17248755897) (lf 17248755897)))))) (node (node (node (node (node (lf 90119) (lf 1108019664322756792) (lf 1130531064315183192) (lf 90119)) (node (lf 1351843) (lf 963849490866397200) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 9298077826646756917264) (lf 8523341879) (lf 8523341879)) (node (lf 16980353181) (lf 9298122883533751631926) (lf 16980353181) (lf 16980353181))) (node (node (lf 40133315338247) (lf 3383707) (lf 7969732107153134878732) (lf 40133315338247)) (node (lf 11745468587) (lf 878296495806578716) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 100067638165556) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 1130493675819008012) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961448981879765196810) (lf 3350935) (lf 81369229738004) (lf 9961448981879765196810)) (node (lf 12282388627) (lf 1135014320024813612) (lf 12282388627) (lf 12282388627)) (node (lf 14899822734) (lf 9371864809538799108124) (lf 14899822734) (lf 14899822734)) (node (lf 68726792429645) (lf 140754333892628) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 47832447049751) (lf 3211625) (lf 9076626837863919976486) (lf 47832447049751)) (node (lf 171528109367348) (lf 1008923970718318659) (lf 171528109367348) (lf 171528109367348)) (node (lf 9076798002144061571222) (lf 1008916278968844360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101522781798452) (lf 1130511270958104632) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1597575) (lf 9445872513900345131196) (lf 1130534364192292972) (lf 1597575)) (node (lf 125906229502117) (lf 1376323) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575929) (lf 138548935098396) (lf 4362575929) (lf 4362575929)) (node (lf 2089183) (lf 9298122893429356281928) (lf 2089183) (lf 2089183))) (node (node (lf 7379454313395251101828) (lf 3277077) (lf 6789068429939049660430) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 1144021518205829148) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 139650191573046) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 1071941932861472780) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6420178585566483398790) (lf 3260743) (lf 7231871364596804927524) (lf 6420178585566483398790)) (node (lf 93091568025196665124454420) (lf 954870335466537012) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 6715398556030482104350) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 1130538756467507222) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269787) (lf 3277173) (lf 140749836959800) (lf 1269787)) (node (lf 1007679) (lf 100065222246416) (lf 1007679) (lf 1007679)) (node (lf 15101272279) (lf 9371729710346070769708) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 140754334187576) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630683653) (lf 141304359002305) (lf 639585919246123016) (lf 4630683653)) (node (lf 100616656707719) (lf 13087719478) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 11678318638) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821465) (lf 747682759421771784) (lf 17248821465) (lf 17248821465))) (node (node (lf 42334217707533) (lf 3490079) (lf 747675608838094862) (lf 42334217707533)) (node (lf 4228243495) (lf 1134996726899245086) (lf 4228243495) (lf 4228243495)) (node (lf 13758980235) (lf 123158993305676) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 85221681184782) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 3473749) (lf 9076626836764408348708) (lf 9731940489)) (node (lf 1499191) (lf 918844286085726280) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 918828893258481708) (lf 119311307530437) (lf 119311307530437)) (node (lf 1958063) (lf 1130522264732368932) (lf 1958063) (lf 1958063))) (node (node (lf 14832345229) (lf 3441021) (lf 140750642348100) (lf 14832345229)) (node (lf 2056363) (lf 9297870661063897497616) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 9371909854331165917228) (lf 2056413) (lf 2056413)) (node (lf 16577781975) (lf 140750642962500) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617319431) (lf 17248821441) (lf 140746615734280) (lf 2617319431)) (node (lf 128104447402121) (lf 14362001475) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377182341) (lf 112161729380396) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876131) (lf 1130534357481406472) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093893) (lf 3178801) (lf 9076473705580984451092) (lf 112710479093893)) (node (lf 1071952929991475342) (lf 116561320149076) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939107644646129676) (lf 9371657643955939688476) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 1130494775867523092) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 3539291) (lf 972867685371740196) (lf 46732801187861)) (node (lf 101717107859607) (lf 1008918477656555596) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 1008905283852566580) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181802728) (lf 1130511269750145062) (lf 17181802728) (lf 17181802728))) (node (node (lf 15100797073) (lf 878288798419763216) (lf 140753058463814) (lf 15100797073)) (node (lf 12953559197) (lf 9371729694952907980816) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 9298077843139431333934) (lf 6510321693) (lf 6510321693)) (node (lf 16577798361) (lf 17180442651) (lf 16577798361) (lf 16577798361))))) (node (node (node (node (lf 548875) (lf 1024123) (lf 1130537661385048152) (lf 548875)) (node (lf 1351717) (lf 1134986279256612880) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 86871887822876) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 9298059838636526469184) (lf 8523620447) (lf 8523620447))) (node (node (lf 1188989884648439812) (lf 3293449) (lf 1153012773467504652) (lf 1188989884648439812)) (node (lf 15772016811) (lf 878307490923020316) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 116560312827956) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 882790748511567884) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387271) (lf 3506497) (lf 7231862349700968775702) (lf 96216999387271)) (node (lf 1482805) (lf 878307492130979886) (lf 1482805) (lf 1482805)) (node (lf 130856783528078) (lf 9371909845535072895004) (lf 130856783528078) (lf 130856783528078)) (node (lf 16980484331) (lf 828747553654112278) (lf 16980484331) (lf 16980484331))) (node (node (lf 100615985488019) (lf 3342697) (lf 1153029267886997542) (lf 100615985488019)) (node (lf 106115288719529) (lf 1144031966183538774) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 1135019267558703180) (lf 1777753) (lf 1777753)) (node (lf 16443662517) (lf 1130522266074546232) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 2089087) (lf 140753327317100) (lf 1335443)) (node (lf 8412490009117514285188) (lf 13087637548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559225) (lf 95668115193886) (lf 12953559225) (lf 12953559225)) (node (lf 53332690018385) (lf 9298122895628379537484) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1006739467) (lf 3293463) (lf 6125057700878335901710) (lf 1006739467)) (node (lf 130304812884133) (lf 783713201077731358) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557845983428) (lf 117660629778496) (lf 127557845983428) (lf 127557845983428)) (node (lf 7047274567) (lf 1107970729880502284) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 3195211) (lf 8560036937906308562980) (lf 44531361898509)) (node (lf 134702859493557) (lf 954863182198366262) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 7896071241543333707806) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1957999) (lf 828752501791981604) (lf 1957999) (lf 1957999))) (node (node (lf 1302683) (lf 3211639) (lf 1153051259327840312) (lf 1302683)) (node (lf 1548467) (lf 116557896908816) (lf 1548467) (lf 1548467)) (node (lf 14564368585) (lf 7379517379178834346028) (lf 14564368585) (lf 14564368585)) (node (lf 69826975162423) (lf 138001863278660) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 11074084997) (lf 17249067233) (lf 666607517010395144) (lf 11074084997)) (node (lf 127005875364007) (lf 13087801408) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 13423149128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827459) (lf 1130511267736879112) (lf 827459) (lf 827459))) (node (node (lf 86321394720907) (lf 3227941) (lf 882783597659455502) (lf 86321394720907)) (node (lf 7449468943) (lf 1144001175226966046) (lf 7449468943) (lf 7449468943)) (node (lf 44535388921925) (lf 123159530176596) (lf 44535388921925) (lf 44535388921925)) (node (lf 197919140266084) (lf 1044920335231418382) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 3422724115) (lf 3424599) (lf 7969876235535350530084) (lf 3422724115)) (node (lf 65425170178103) (lf 963880277192015907) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704738771093) (lf 810743601713020974) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718439) (lf 1130531060825522212) (lf 17114718439) (lf 17114718439))) (node (node (lf 10551960982613777399822) (lf 3359103) (lf 1153040265016705092) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 900812294115098640) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 7379517380278345973806) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 16844980294) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 8560262102494514708488) (lf 4764852231)) (node (lf 128105521160329) (lf 15033983072) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 138550008840236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1130538755527983112) (lf 1892515) (lf 1892515))) (node (node (lf 7526974222789667537028) (lf 3391797) (lf 738671708118220820) (lf 7526974222789667537028)) (node (lf 3154485265) (lf 139649252352126) (lf 3154485265) (lf 3154485265)) (node (lf 130306960629957) (lf 7084333436405832597532) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 1130511268542185492) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136283283) (lf 3440993) (lf 1098968476817162276) (lf 117110136283283)) (node (lf 135801968418967) (lf 1135019264605519939) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 900819992307105846) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986896979) (lf 137999850012710) (lf 7986896979) (lf 7986896979))) (node (node (lf 15101075613) (lf 774698305241579536) (lf 1108004263508508752) (lf 15101075613)) (node (lf 16980091061) (lf 7084369458605781860368) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9371954891426951331886) (lf 8389369933) (lf 8389369933)) (node (lf 17248985305) (lf 118757658394704) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 1130533264412213352) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1144021517400522768) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 98966515908636) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 9371909865326282195008) (lf 8523603999) (lf 8523603999))) (node (node (lf 110510650499207) (lf 3293453) (lf 7969876222341210996748) (lf 110510650499207)) (node (lf 3020251149) (lf 918820090991370268) (lf 3020251149) (lf 3020251149)) (node (lf 44535120437257) (lf 139650057355316) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 85221547048972) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745239183) (lf 3195205) (lf 8560027923010472411158) (lf 11745239183)) (node (lf 64324987412501) (lf 963865983540813870) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750363153) (lf 864783498035593246) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307900154029) (lf 137998776188950) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171532423) (lf 3244399) (lf 972868784883367974) (lf 118208171532423)) (node (lf 12953526453) (lf 1144052852273938499) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332425) (lf 1008923975550238806) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549813) (lf 1130533261190987832) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 872488965) (lf 115457101795695841518534718) (lf 1130538762775740532) (lf 872488965)) (node (lf 10846928735012479320070) (lf 13087653934) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 698134917183275016) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9597722763) (lf 3440925) (lf 738668409583337486) (lf 9597722763)) (node (lf 1062944631225090188) (lf 878307491057238046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 127557845983368) (lf 112163608428616) (lf 127557845983368) (lf 127557845983368)) (node (lf 7449927719) (lf 738668406630473742) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140957193) (lf 3457357) (lf 9076545771971115532324) (lf 1140957193)) (node (lf 103915996881045) (lf 918841539252813888) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076869) (lf 8265105202209998159902) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718443) (lf 90164651393051) (lf 17114718443) (lf 17114718443))) (node (node (lf 33537050976269) (lf 3309943) (lf 972885277557702724) (lf 33537050976269)) (node (lf 1564851) (lf 139647641436176) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 7527172396562072010796) (lf 761931) (lf 761931)) (node (lf 13798700558169410289718) (lf 1130531062973005892) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221601413) (lf 17249050849) (lf 882780298453483528) (lf 13221601413)) (node (lf 8486285992611741450374) (lf 13691543628) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 15033761888) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 137997836746760) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3162407) (lf 140747018387470) (lf 112711552835723)) (node (lf 96218744414351) (lf 107214062026798) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 138552827412566) (lf 59928820162629) (lf 59928820162629)) (node (lf 197919140249672) (lf 1130534357884059662) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 12013723795) (lf 3277145) (lf 90165322760228) (lf 12013723795)) (node (lf 65424633258007) (lf 1135017070347386952) (lf 65424633258007) (lf 65424633258007)) (node (lf 8117540287063797563540) (lf 1008901985317683246) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248936173) (lf 1098968479434702884) (lf 17248936173) (lf 17248936173))) (node (node (lf 14966579351) (lf 3506559) (lf 134148203872326) (lf 14966579351)) (node (lf 4094074925) (lf 7527046280379342618640) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 9371765740242601426990) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 138004279394374) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9597689991) (lf 3293443) (lf 639588118269378572) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 17046683683) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736542807803314182) (lf 105564793733166) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 1130481581190922252) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980976582788) (lf 3178809) (lf 7231871355800711905300) (lf 7527046286980976582788)) (node (lf 167130062766096) (lf 819749701120606252) (lf 167130062766096) (lf 167130062766096)) (node (lf 990904631520952460) (lf 9297978754052024352796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960523) (lf 1130522263658627092) (lf 7449960523) (lf 7449960523))) (node (node (lf 810733704834072708) (lf 3539297) (lf 9076770951952484466724) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 1144026468625399884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 900825489865244736) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 1062940781927301158) (lf 16577880243) (lf 16577880243))) (node (node (lf 123158188507292) (lf 878301992559493136) (lf 140753863868496) (lf 123158188507292)) (node (lf 9298023808193998979228) (lf 7379562399781945344016) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 8265006135112823734324) (lf 15101305037) (lf 15101305037)) (node (lf 16443449529) (lf 129752774836304) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1597573) (lf 14020088513050675216444) (lf 1130537662458789992) (lf 1597573)) (node (lf 99517145063557) (lf 10940039198) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325167) (lf 112160655638556) (lf 17114325167) (lf 17114325167)) (node (lf 15101321375) (lf 9371864833728054919240) (lf 15101321375) (lf 15101321375))) (node (node (lf 110512261111941) (lf 3260687) (lf 140746884169740) (lf 110512261111941)) (node (lf 3020201997) (lf 1008895937198424092) (lf 3020201997) (lf 3020201997)) (node (lf 57730333810761) (lf 116560447045686) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 1044920335097200652) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3342661) (lf 6789149499130388987926) (lf 96217938911367)) (node (lf 64324987297813) (lf 1144009973803499566) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 1144006674933071902) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 1130533258909286422) (lf 16980484301) (lf 16980484301))) (node (node (lf 963857191810515078) (lf 3482023) (lf 7969876246530466807864) (lf 963857191810515078)) (node (lf 516157) (lf 11275468816) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 7084333445201925619756) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664330421) (lf 1130537659237564472) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1409392645) (lf 9445881521099197104318) (lf 140754334695542) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 13087703092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 123155906297886) (lf 1614019) (lf 1614019)) (node (lf 15101321433) (lf 1130484879457419272) (lf 15101321433) (lf 15101321433))) (node (node (lf 1155085) (lf 3359007) (lf 9002749776382260445198) (lf 1155085)) (node (lf 1433647) (lf 918841536971112478) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 138551887888456) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 1130494775464869902) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389073414974177288) (lf 3244369) (lf 828752496758816804) (lf 10035389073414974177288)) (node (lf 9002857885867424759956) (lf 1135012667535679552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 810742502201393196) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958119) (lf 90165322481691) (lf 1958119) (lf 1958119))) (node (node (lf 85837127663780156267462668) (lf 3219847) (lf 1044942872669454404) (lf 85837127663780156267462668)) (node (lf 1466539) (lf 9371648630159615164432) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 7822338316140471222316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 1098986071620747332) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7231862348606289805445) (lf 141304224555201) (lf 1153029265873731592) (lf 7231862348606289805445)) (node (lf 92919941079177) (lf 14228414548) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907571875973) (lf 98967589650476) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 1130531058946473992) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3309863) (lf 6051207677487115059220) (lf 95118293082253)) (node (lf 131404458746023) (lf 109962437656611) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 139654889193596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 1130485979774369812) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004465171) (lf 3391835) (lf 1071946878650204196) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 954875276826345539) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 864790095776448564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753462198504) (lf 140754334023716) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10671595665) (lf 13087408144) (lf 140751984590918) (lf 10671595665)) (node (lf 8389107757) (lf 7527055287578597376016) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 9298023799943902789678) (lf 1810525) (lf 1810525)) (node (lf 16577896633) (lf 138004682096710) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 6789140486433576091660) (lf 11208351879)) (node (lf 3154485291) (lf 878288799225069596) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 117659421818926) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1130485979237498892) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750407) (lf 3359035) (lf 9076626827968315326484) (lf 25840603750407)) (node (lf 92487031301390908245950482) (lf 918828892922937388) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1062970472097415308) (lf 9298059818845317169180) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 1130533258775068692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087519248516) (lf 3260771) (lf 9003056033251550101540) (lf 954862087519248516)) (node (lf 1515577) (lf 1135023662652096579) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1144019869743693888) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329415253) (lf 1130537658029604902) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 303139) (lf 918823943845543952) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 9298023783451228373008) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 9372080995515052818484) (lf 16980353237) (lf 16980353237)) (node (lf 15638143161) (lf 138005219033168) (lf 15638143161) (lf 15638143161)))))))
set_option maxRecDepth 524288 in
private def p41231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24529c5c67f0da54e269c186d2a70f1b4c9c2d30527074b744c2538186d645c29bfc2cb04754df621b868d0a72114a9bdc8910b17241c495930488eb10e423a42d7825204c485b931705c20b5c99984f309da0ad428283e50c3607e22c4c5890b96162a9bcc5230b0d4dde3b886a10cf54dd629d8452a6e71a842a589c2a42b10fc90a5371807a023a9b7c6ad0ed61edc2b99156a6db014c9b5c1c1262d4da61ac934ca6cf45cc3fe913ea6cb00ec01b9084a6c715a465d53618d7215cc23c535f83ae4cb29aed33b00d226349adc08f111f25a4447437b80f202a21bcc379076e0dea9acc04b02824c8a967c1ff259d4d36100934ca6af068c0d0801b022a02929aac201059208ec080935391b622764d9889ca6a3006c00b819c82b319dc33193130ef611bc0ac934f802e067a9a6c6b100e208f29a5c201029a0d4411e9349831623749a3c99911590d1613784ad01590d061a283af06814d160d588110c1e1034419920903994d0e3108582a4b7189c3a18838834b107c92d41a1834a008c0d052a18f8a4a829a0c20700aa08aa99fc4c30a0d4cf60a9817691cb267c472533b8d5e1b4a99cc921260d4cde3ec9172a66b1a9411945498a921772999c0b701d94cc661a8c31070230ca997c41706e54cb60a9819e931f241c4c7532b937a0a9e4909304842b07fc02082a704294ca60a9817ca64f05d419f5325816e049a991c0b701e14c86104931f8d92096a98ec41124c14c6e4ec89058756244c48249d586be275447ac9bb11e94c6615a82bd051203ba98bc0b701dd4c560d981ad01dd4c4e292877aa623261c4d1c9bf13454c3e105828900654c3603492eca6170d4c11e5309804a19ea983c6bd260b10e423b5303887201d423c530191a2269e4cc89a6a5ff0824363867aa5fb08f497dc91111114be613186c700f6095a97bc08d119b233497ac9bf11154bce4d988e8a5e31b4411d92ef92222612473c9bd11cd4bb621c8477011a4bae49089bd11114ba625184891ca54b9e14382e2a5cb3e7c18c8f02a5c715044e38945937625124e1c43f09520144237487f938621fc970c96d0c6d114621b8450a5bf10e423952dd937a248296dc3531add4b660ff8214903b203c40e52d780f2029296acbb1174e061c5ce4773902e1dca969c4370d06125422852d1912a233a3b9c7730bb94b3e18c8685008a085a966c68309321b4a965c38311ae26f447b52c98f3e20a2963c15302f103de3158421107d03ce079801901ed4b162fe845509ed1f5640a86230faa20f2961c6eb0ecd4b0620a88150f76213441e52bd87be1c2c410482b92e625d448745b7902a105430e8853107a1b141f485f910561be40bf44e98c3a4af2271c4e30b6e13a295fc8130bfe1e5441652bd902a214c95dc415107d15e62bc888111854ae60d486370a7a06ea95bc603105505fe409882910561dc434d867a82f705ec00d817ea56b081c02786a3066609a411840ad815a005c05552b380f202aa958c05b08d521be00a886f10d94abe40a87bb107a172c3bd52ad8c7220d4955d20712d5210620f8840a5531a5c23452a784120d9c1328258a54b1aac36a52a38d0a0852950c41b10754a7e3618258a53b0f9c0fa529b8f6e1934369529983f617ec0f952798016000493c529786120f2a94ac5fd09f54a4e3ce8806a51f074c9478126a523016c0be528f8052067a946c86303f54a2e4de898490eb21d44ab859a929f06b44a74841902a210247dc99911f54a2621f820700ba00ca943c5230bb94a1634e84ef08e1490e2fe85dc93530a1c15940098012000492148a5937e229243cc87913513b5676b8ed50bb94a0e93d8986a5031a9402e846ca4ff25a448e527d83a606740148126a48705a4921859aa4f726fc46648d582a6016419c817c90fb21f446a40bd836602f293cc6830da648f422952779332255a4a7c5dd076a072245fc94f117d49d62fb925ca4cb499445f52738e5e0ba2443c8bf110e25ac31c5271902a096c36386c9108149be3648258a4db082412d526b82ae0672934c1530339499e09282e8a4cb27444b5526382e605b40195261850e0ba292fc5fd0aad497626184f6a4b720543138753107d496648c88959366225292bc39b18b5229e4cc88a6932326cc4c85243a486229292ac8131055494e4df8916a4a325ac4a5c9d11295493e45a896ca49b483c4b6494f93a22702440c881129d492e6218cb503c230a2924c91d12d2234a923c3e5245d491637884b8a48726fc4aa524191e226ec45b483b902a20ea91fc6d3247b245c4df8986a47723c44dd89c6a4730a1c17252379106272a91ac0bf0e0248ba919d207138148c6105820d079548be14382b8a45b204c1f9872b1059485e4079216a45748642145229921622d64e288b4a44f08641f582b2a44b242c477c9c511dd488e22084430bb948860ae877d0ab1487e180921d850e0fac1e5521b835217cc0dd5219a41e242a90bc5f3103d4856350846e92f3232c488c9bd11ad2216442891090d721ac4bc865ea427054c01952118a461562907c9c513854836484920b93a222fa904c9d7118f25d4463520793a2273a902c0bf0571480e1f582b4a403197c4c289bd12f147fe4e789d11211220e44188ba8c7b06a42f383d3037518ee0d5861107fe07322dac63d0b6a18ea8fec6ff078a17728fdc4c90a09) (ReplayFast.packedGroup 6 0x16641c2862d084a07ec0fb8129028e06d40659084a767013405453398d2e4ce24d5c8e10f12241c4d553b183a6067a9d5c051272f05140525365854a4e9484253398a9a4eca6b2c9d111fe0eaa008c6f30f6e26bc4dc89bf120e25ec458865f0022062a095d3dd13864532055d16901564eec095488d8a7a166a326c3eb068513c610093b0870f186c324412ba2ae04ac03d912b0d7a44fc03c9113087201841c391670ad213c21c3c07b00ee01e4256912b227e444c1a890b719360b24a048c78825744fc8ab8061002e41449cb9167111a44ac9fb91710c9a444c03e90b70fc23594094812b267242144de888911ee023c01c90ef03824ef499e8425061e0e1a6b2d1571aca4142326c5690c99359603093aa92af1154077488da0a201fc85b813122ae41449cb91670102444c2b480170046359401c936521de07040bc85310b36255c4cc888c9acb455c828939722ce0204889856900c23594045539780c24f2c040912b276a4e5a9e5d13f0872018488987e70fe645c48b786b90ae60d549b0876b2795504e32593049acb2244483892b08e921e607e930c8c9b10e4a0f455f8a7e359212cc3512771076e02680a48157076c82891690abe4eec8ab8129227e193488994130156028c25684ab009a459c8a690ef04b221e48955413a27e1934889812904ce44ac43c93918de2029243cc6bd00ea080409480190036012c842812d216e074c093819d260e0afc1a393911251193609480730c9a02ac0518879095a12ac0269167229a43bc2b4941c8c9b01cc21c826722561af41a8936b277245c44708907125611e42b487e722cd096621c82090d8609641a3837122e21ae42b3864c90f30d1c1a88878a53f4d4c08249598f960de22afc1db20a245a49dd855e90f344ac104929e8abf455ca0d88790de21b7c25684ab22ce45344ac855f225521b602680a28abf157c02680a3280a21b4842455fa29a459c89f90ef0a76504c8b887db22de0d0418e8c8f0ab7156c2e1855ea8271af421c856706a619329d1c341063a2e92436c14510da42da4acc439041209641a3837122e21ae42b3864d21de01340518257057e50140a29085216e01bc48bc0af2825193629d80470b3625544ac89bf12d2245c4db84530c9a1eda43cd157283644fc43c9421225644fc43c916727464fde03a93f6a843459c8ab820904ce1b0c12c80a906e201440269171229a43bc2b3853b197232ec29185570b82160a43cc4390fce1fcc8b8916f0ed621e4054826722564e9e03a93a7012521e601a8051009a4534877868d063a14fc22988790f11507e35e84f186a213c2a0dc6eb283550760a6853b0316166c458890712b5506e889913f22ae506c895835119360de43f387cb26c6459aa0dd11322ae082413386c304b202a402694190fe6459ca0b9362a83343bc89f916f06820c7464554178f9616229c0c5610ace4e040d15415887e11baa09d40d273d504616b8478a81f4c14a06c105281722744925391a72208fa9aac5d30b9a160a436c6bd00ea080421c82c9015e08ec9aa88d911c2072c4df890710da24ac23c8561265a067c877814b007e0052278c4f108f150269978417077e0b8aa03c287056d501602581470145500e11d82f711cf239c46b53a58096051c05248a9937a22a20edd16903b64e92a00c3550f6d4ffe1a8823ca7fb174c2c153eb887e015c9f553fb8c9e1934325857326c20d549e5c92927961eda9eec54d0a9e4f748a653f9872a07ca9fbd39f05ae024a9f6c4c30a154ef602981c1258e07cc0fe85f503ae1922049c2010125076e9dd9157273a45c489f806903b64fb489593bd12514fd6379870ca7e7070407753f1829a062a9b5c43906b24d84278d3b905af4e4449441db841201a40948f451e8204c409b90b7210a02dc9f68921137a22249f78035007a00e48a690ef087e4dac0e0803309e213b40aa85dd03b60b5c99253ef80d2023a9f6c6b926094fae279846ca7d304dc842803d0072453487784f326d54f9e0e981a0a7cb18842ee53a7a74e23829cbd397260d4f8e35a8734a7c31ad4982536b80a604a4098936b216d4f7e0e0805301dd162e2c588e0a7bb1a348b753db89d617729ecd2eb01214f5e0349304a7ab1eec33d53d380d24e7a9e8c64b261922364468090a79f241c4dc53cd937e25ec32f53cb92d226da48ec20904b121e643c891ca793222c04553c78f6a022a9e2c7f922e54ea603493a901154f0e8b787ed22e54c2e100806701271aec98540918122000404953c186d209629dfc437007a114a9dec35312d2237c9dc42a38ac20d1c0d1429785460a5c1d553b3887e4eca9ddc7fb22e54bd645a88c08f730a3c1e547b5a5ea245a328c7b90ca21ed29dbc03d26f94e968b49157274a4edc8b453b380b64eca9dcc2010d7a08f2953c6c3254d4ede9da87e722e21ae498653b5806a00f401c90ef229a153421f86972767129c23752fd84020d4497e8090a7630b2411d53af92524e4411d53ad80d24eae04893a991224e9e483892b260d4e968ab806922ce0244448890712564e7c9d1d39d22e14e860e08053258d4e7e21c86b90ace11e29cec7e122e54e6e3b587b6a69b0d4418e92cb26994e6600b80270d42152c237537ba6f6023a9cbc921137a2224047539584ee313a9c9c7e522e54e464b488dea71f1ff48b9538da656)) (q (ReplayFast.packedGroup 6 0x1abc21c88b1052e444c2b48479125225a446f80ab26d222b214bc8b10156455c0959167091a414414b804d0d5e10e403c8153270211e449089bd12a6166c29892c702fa0e641c68477014522c61a780ab22ae04ac8b3848d0d5e10e489f88b1222615a4a0893fe916344fc8ab812b22ce02ac246834f27ee45c482882970d5e01e40a982a3137a26149ee93368547080421c88d7124208f41518478869f4144895807b0156455c0959167091a1abc1a78263273a45c49cf892912d22634a12447783be49a21a7d1570256459c14b913f069e444c05586af087212342b48479125225a44c6933b27f650c48b8434fa2ce455c0a9834f125225a44c680ab091a1abc966933b27ba4e2c952914d0cfa45bc8b5916d087e154c37c92910f1e4bfa1a7d05100f602ac24686af087211e49cf856122e2096e1b881a282570a5c8ab936701561abc23b847d0906453421f854d256241449b9916f1386199c330869d025644ac12d9113009a0d449ff88d7137a23dc1c1830f22e605f43f1814b069e45c212dc04d00f222c4052412ba2d604ac828804d015601ec05281290d9e26144c489bd136626b447488b1222623fc15f825b068e4dbc9f448ffa0a24d9417a48b182a64b1c01980e10c0a15fe26384fa86c70d8c1e54477825650dc055412ba0a202ac33e868302550a5e8ab8477052e43bc2bf88ada72645c22bfc57f0155223621981fa9083130c27d434d8ed615cc1ac834c88ef11dc8b3474d84020b2c978458b8d5e162a2bfc48d0ace4e7c49089bd12a6223223bd38f052d0a9e3118840852f455c14b9167227e43bc05586af0e9a44ac15391130ad24d2a153d16720a202ac35790ef091a44fc3a6912b11fa4534028843f27ee45c47a28f41054e26f44a989850da64f749c5867d22de45ac23b85610b0215fc2cd8531250911de3b8843f01561abc21c847720a201e405586af0342068c0e9802f216e4ebc8b686c50df219ea153c0ab0d5e0a9a3a6c0ab091a43bc357843920a2082403d88b122e21b2447f91130ad211e44948921124e25a44de8999131a254c456859b27e214ec1a3914d263e10fc3a648ffa1de22c48b886c9041202ac24686af087250b447e914d087e4f043a6474b887e1dc49bb874b0fad23f602392cd247a4dd2458c0ab091a4e7c4948969131a02ac35786d501550a5e14b9418869f1dac1aa8573069b062c3db93cf11610a5e877913f20a202ac8ab8483229a4dcc8b7831d06821b3414b827318910a5e9f490510156455c241914d227e4dcc36687a5100641440559157090645349b9916f0ed611f4028807b015202942c786af1e863cfc32393a5028a324c84290b70b6a25ac4e889cf11fe0d34643829706aa444a1a6c34704820e0c63988fd059a0b3c48389b90f661edc3098834852f014423e807b014a05149d28a3b190e0d341a7829718be49c42d189c30cc21a74a03825aa4e3321c51d8c9103421ec40ea81d7192e49c43a98508a877024c977d2ef0da55066a0c9156a4df08241b8926ea83350648a680ab28731a0ca1bc6af270d5066828937309525062a1ac5d30b1950ce3149421898614129cec20927394f6e2a0896d128727144a15375886e1a0c9ba528588e24a149ed4551887250822a4c5510a9150c605586d30d024cda229c43708a550be100823ca7ff080435893fe88ef0d1c23b93b8a75f08049f082d5275d11de4708907125611daa16c08104120dc498f542b8d5e4c123a6c0ab259a1d348a65429838205daa13c039011d50963698681284922364469425a2de1fc48b95423823a00ca3a6c0ab254a1b4c8b686810e9a4ddc8b754218ad211e299bd33722dd4dfe100937ea83f1ac4278541d8d06506e35586d0a80704dc04653e9a2e21f8c8b953dd8d024cea9e5c6af27094f064c289bd124211da9cec6c9278141468ab905100d202ac24886af08724e7423b53c5a47a4cea4c7c891131e1b429ddc98f11214e7605584910d5e24a44908969137a2634444808f01224fa49c5916a92f71cd432f8995137e25ea9a4c07126954ab62fe8558a2d3016c237846d0aa24f2a065c60f255900463598010815745a48ab8439273a0184055905100f201ec889912b0d7a032c89f87ff0fd21fd48b3917122de15a41ac9348819702ac82893bb0196459a9ddd39d0156414403d912b00f2444c1a891570d7a018421c91690fce1fcc8b8916f0ae64d263b587b7269226d2055d39d00c2005c0139157015611f48b4848f090a459c8a687ff0fce1fcc34b933908de44fc8b8916f21de0d042d1831d2776324489585730102444a065d39d00f644ac03c9113002e009c8ab80ab08fa45a4240914d0d2e11b423784cd01954f0e21281f2a7770c74965539da2ae02ac23e9169273a1ffc9dd539da2ae4f140559167090245348b4847d091e414489f850d225601d435e939d22e2159c1a9809311c2241c4dc87b70ed64f0a9ced39d22d14f2e26185dc8a1b014413380a88a1314242e6850ca78b4f148b453bd8396067a965c3532596024a9ddd167091e1204828914d04de4ed602880a8a6932664493847a913326f444c49979366265a4adc2a50d1213749fa489391ce0bd22ccc3590ae64d249dc418d8402500a065c53100ea0d442b4825911b2238446b88dd137e241c4de89991126256c47b88ad03160634001800d0396) (q (ReplayFast.packedGroup 6 0xdc4a1681a10ea6079c31487d70b664cfc3ee8663250915c695881b78872060485d8f491e9a460484490f100de1ae4057803f260a2494495889d020a040c16182cd0396067c0a5887b040a2d3c2b881cd1182238c1e681b703922a42958c6af0daa26144c492dd127e4c1428c806f099a41d426c84db21664a9485e52a9a2b643b4841803f254e146449e893f24a62624969914b26e6458434086d6a54f133426c84db22964574952c69d08d94a2e0ac837f00f202940a382730a124a2c28492a50e8e50b2952d28f22ea4604951c56719754a3e35786d5130a4b7498292df00de42e42b390c0a5170dfc8418747285a20243ab82b722ba0a9463241598dda0562374c6e90fce1fcc3bd867aa50b11b42ae52818b96174c2834dab882e0dd22a3d0b5225243b48418201059201b401f80af020a226c44e88db046e08ec1a386530346052c437415980f20dfc139820902b20db60a9935f0a0e1104265803282b3056403c80ab06fe4e94940848908fe43c48a8937322fe0d0418e836d0c8e460a1b6c43f211209cc28486c7015616cc2a387470e7250b4936880306da1d5c3bd917b056e4bfc26d82a508c236aa940c15901560dfc139915b21da12548a5937322c20c74940864722c94a0634085090b6614c43a3942d22c61ab43b586cf26221e220acc0790156271428491fd243e1afc21f8697282a11b4261933f0b9e18a405281a1033e051c183802f09f61be433d87bf0f1a056293ec3470fad49c60829353047527164e29159091245d2937d14d0d7a0b2492dc92b052e08ea916c6c704ad487e90f915908fe453a90fc493090e452a8fec5c1137d08fe94f823ea2d3186c99f49d1a1e2122487648a7914e00524e2c49f090e456a4dfc5c50a0d26f62f392b8937710fc8b4474b8d8a1d2a4dac49126b91d36358874c93671ac4a1d499f894e4ed24ccc0672595166603a8598930701f493e498180fa4a3a4bfc81923f9096e040825a92fb12349ee497580ce13c24b9c43f26ed25a603a936a92cf10e49b0425980ea09624b2c1ff2545244e40792bc8b6f204c96444e98b6e13a20ddc1a90375073e0d581ce9047203c411421383fe084a108c1ff0421085e0ff8216837b06a40de41bf835206fa0dcc1a90371113621b844c889f10dc22741d1835607420e6c1ab039908fe100823e846f080411b4479887211e211dc201047508e61008238906320444184837902220da419c8111065207e407881e88f710e423d4821901e208241ac811106923fe24c88fe9193244c46448bd922622f2496c9751259241e4ba8972850b241c142487b920e21ea450c90711412246483889091d725a4475487792d221da494c969125122be4b488ae912f25a444b4937933e24da451c99f114523c64dd88f09207271448148e3938a238a49ac9c5126924be4e8892e91e727444794873933221ca4b1c999136913064d984c0927f26cc49f4901937e240217fc9bf05fd23b64de88ec90d326f4434465f9306197a4b0c9810cbd257e4bf865e92bb25f432f45bf92ce16fa499c9610b7d24c64b185be925f25742df492d92ca16fa481c95f0b7d130649884c0920324bc26048ed925a1302475c93309810eae48183aa91c724041d542ff91d60bfa439c8ed05fd0a164718284802b21cc00a487190e20052434c869002921de43b801490f721ec00a521780de4f828b9c079280945c603a93b8a2df123c9e9516d840e4cd28b5c20925f1459e40b9312842b1a2c10a5157902a496a8a6c075260d44fe40992b6a25710fc9585113902a4aea877c43f2551056e0d8815a8ef7205c3bd429184160a4241cc815107120f640a883c907f205441f42578412095a12ac20904a907260d681c88467081c1194231840e08c2116c207045908be103822e84a70824129446b887e11aa238c43f08e11bfe40c86fe9053204c41448279026209a412c81310490c36106830c8a5f110c297422b840e08aa0eec1af03b920b6409882ca16f0f8490b446d887e11b2234c43f08d13d16040926e9e87020495347d588361f5207bc81501ed273e21f928088e7180c916446f80de01d4857412b877e0ee41ba40ab88de11f48ab843901561abc095856108e611de4948969131a1b52095d157025601bc85b9051139e01e423b814503a63d14051447788de455c0958075225601bc85b9051139e01e405081d3251e09040d0446f9e8618842b09157025601bc85b9051139e01e4055846f22ce11dc842848327564532842c6af08724e24239446f8ac241444e79157025601bc85b8075225602ac35784390b1e1234239892912d2263499d92cd254a19f48a6916d087e0144170846f285a148c2c14f43a2ae04ac03790b720a2273c03c8f43256602a408a8f458036067a7a1c9cf22ae04ac03a912b20a201e403790b726ae09040a29051139e455c095806f216e01e494748fd9132245215ec49911f908f6358820125de08f215bc2b707620af27a0c5c50a153cfe3a38760939f444c095807322ad26e6358820105924bc24d6c0af020924863a3876491ff011c9ba48e9839607ea470c051095d0a8e35782a325164cea46bc69d27d522ee20b921e916322ec1d589751205096e0a9825a915b0c3c0be4477a0a202ac340868322de4dcc8a6434f80f6098c9ce4297920e2382095c34f0156455c0959167091a) (ReplayFast.packedGroup 6 0x8fe0c68c4f047e42bc0c690bb0b3202aa4e1d23d0899166685a86b10b32453409d92dd20ea261495e86d1216619fc46b90bc8b331ac45d5809b216a453449292dd127e261428c92bd0da213349c090b28a1b4dac858423f831a313c0c68101015604d49b7806b04e62eac0a3823f0a1a32ea28dc5190da213349c0450d8ae615a45a7850d0fd644da286d2a9030e4bba11fd15b2252420c3589114836f18a420c81dc831b02ac0c681b7215e01ec988850d256d06de080818d215202ac11f92b726224ce4852814d216a16643f390c0831b08fc08080ab031a01ec0db826701524ecc3f9803500a2012c9b087f90ffe0d0489d915500d6420c8769161229602bc0a6831d0a7e10dc87541b7831a01ec11f810101563d240db805126e601ac05280a904c6051c88d80af0a3616cc94f846a8a374ae492d8f490a6215344e88341029a00fc18e8169147a28e20c6c23f031a1ffc055823f031a4a2c08080ad0ff2051c88e938f08fe10e4035851b224a449c83e93730d2e4ce40579135138643a41a08531029a00fc18e90eb82d228e651c88a68a3702ac11f818d2516040405681290ff2051c88e938f21d6146c89d50eb88724ce4100806b0592146c83f90eb015e053401f887190e204129c7c7f922c94e26028869708d94ace3a38508a517063411f80ab0ff244e409a818d04de08fc3fc9149031a09bc11f851b82021fe488e806b06a2459428d81472515146e080911d06a22e9c3f38378831b02ac9c4818d015a04a49c780ab020206dc03581470a3506360559389271e04040db806b026a063404a93a50a37445488d418d80d60b249c7823b11b624fc97981351e9201440528021272602bc88d818d05ea109414980f1099a4acc0e581fb0c5a146a9c9d38f026a27129c7c6b10d7a456a9c4d129091244ba94fc63f267d496e8bf848922c1446e84484892105445605789c5859249c211fc0ab138a08fc85c84872169271690f805100f602a413389c4847f02ac080911b138a4454137806b015a04a40a3925b015e1fa411f8487225a45dc35e82c90ae60414a05847a847f1fa4035912905924a7c8b18359047d4a7e35d87e922c5446e0558101222a446c03581352712051c92d80af271e121c89682c9253e09629c7c0af026a01ac894835105924a7c11b5389826a445488d938f090e4e24896538fa2524e261a882c9174e50245d14bf1a27a44448948351026a0b245f8940917b949be037926f22194e0633e846ca6ef445c9bac6af260a4e0c36a536fa21a01b49379110a6d70d4495453678606056a89dd13d08fe44ea9b2c26700f6029a9b0d11108fe443a438c89d10e14d7e2ab85d309ed4d760218f4d0d5e4e329abc5690ad6458a36bc9850dab1b5c32586d4a63f41ec2b49086a547154c90a525ba106121c84351418c56077288dd13d090e450288ad115090e44422a3cf391e7a17720dbd117091244420acc35106a6446a080c0ab00f2056400d803500a2012c0db931f033e072c2a380ad0252040444d90752166136492d8f4521824a8c9a9d0b90ff2430a92dd0af229a496c492489b80de4bbc9a58f450d86095c15f8109113622749298925260a192c35c915321161364228534b80de41f489392f1015e040c99bc89b113a494c4928c03a8261142080c547015a04a40ac801b00f2067c0e581a3263e06dc026804b00a200d405590b52106452c87680af09b2079c08086c304ae0afc601844f122a22640834c038a6214ec2d9915882030d1c85a9083225204d40804547836e099c0ac809b00f2006c0d18347033e4c7c026804b00a202ac2a392a9215e04d49788c03266b18a499f4547a16a420c0978546a63f06dc0ac80510156487c3fc80ab22ca455623f9154a6271fcc2ae4101815e01b41648100a62342d423f90b2a60f246492dc93f0a3106de0db80ad025201e40ac801b03460d1c0cf80ab00a2012c7a485090c524cfc92d92f98d8e1d1c12b52ef80de4534492889d0592042292dd25b1b024aa497852bb89b236020dbc1590096014401a80ab1e9206dc85d90b520ea42cc35792ba836f02ac03c815900a2012c00d819f0396068c7a4809b009a4bbc09a862923fa4cfc03c83471e924aa40378c0325e20dc40db86af260a249496e889d130a040c05792bd21014bc683e84d9224d4bbe841812f17554aee7a69285a47a4af27a4cf4922b612548a55143a57a1a0c023898724a6114a0acc079015201e48a181590156099c1379125216244f435e82c900da04d411d88db113a041405780a5028e41fa8a1c15900f202ac05280a90252051c94292bb04c6450c958913ca577496c95d92b121754aee237926f256244ba942c079015202940a3812902b202ac95d92b724b61224237912f250a4222965c06d283d4b26358823aa57b1a0c36852bb84c64ae68a1848922794ade85d848921694ace03682c904764d4c08452a9a29a0b5c8b8528b859245c446d889d135a4232942c2c9015e1af4938410182024d4c11b525ba16a420c0579129059201b42a3810502a622740d188db068e08da7a6c4d925a51dc6405877110113d26244847f22a1056603c80a90dda05625a7c46f217249bc8964a9189b232da2b8c06f24dd0db692d914c82b30dfc03c827304120db49458079015605640528129274a14241bf82730d8e4a048fe92a90ae2)))) (q (q (ReplayFast.packedGroup 6 0x5014361891d068e095c15f8101095612b423e8f45020e421c8bb80af0d72503a083c06f11fa042499681cb020e226c44e8043124a4e7c845410980de04247408e8520f2422c318859c821301bc0578043020a042444e853b124a4e7c87948fd80de420448b9152859b08fc08181010956452c133807b280a420c05584d908fa14245fa875522b906368a78569221d042605784d911f9040e055810108fa08fc03d82cd031a12a488d813522a201bc08490890096051c0818508913f103c21a41098086136444f4103815604d48a8806f08fa47f4081810921e2011c44f84d722f61d5c8c1493d8c6e240c4b6489f8a3224f449d925325ba300a084cf3b021218fc2834103815604d48a8806f0872422492e80af008613644fe8c050a32274449d8103222d06360558135059a01bc11f807b020211f444f9175031a02840a39089015e254c8be86c704ae247415f8105113a249423a939f0ad246041b8911692a701bc90b82cf2819063644f82cd020212bc11f850922ea496c88b86c723fa4a0439c9175031a22648c0418da2ea08244b9825b22fe15640c690f0913f0b34037810108fa4dd244cc567176118be364825688ef07041a042cd82020b342c7847712a611f405581350daa261c4c49253127e28e428e90830c5a012c0a3862f1e7643b2317c6d5130e494c34180470c5e114c356853f22c61f748b0462fa28614fc8b087ef22c90b36166915b22b208fc131807b280a420c05780ab026a040423e8509069e458c356826300f61b1c8b5891d057e0d1c1b3911100d64d5c082889f1132258c4c2929a859b040423e80ab22b612bc89e8051026a1b544c289891316459444c92f3127e23ec28c851d059a051c84184db22ba0bde3ab8508859b08fc03d9159015618bc3169165026a0bdc15f82cf05860b348af86c724da0d1c3ab915d09b6420c79b8f3b838204240fa86290a0d3cde8af8f3b1e6e43b41c283830e86109c1888bb711c644764e98834935b443c840806b135942f6147867a85ef0bdc083842511d1042626184cb27e5041e0848007020d41f64cb86d68edf17442ed85068daf0b3c39a46518aa611c2318c62f0c6201bc35c939f0ace2494493889d132e258c08481050f6e194405a86570ede103448189d327c620d232ac62903b902e637e80b9052111de8ad84ad22b111be51c84d9260d08fe080847d0caa42bc85a86bd047e42e425684a9217642cc87592bc847f195488e80ab0dae04ec83a9173215242bc08090b50d7a11bc23e856908f2249c4958963052e11dc85d8259047e42c223bc10108fa195485780ab223a42d435e846f0dae04ec83a9173215215a423b84788daf195485780ab020242d423e86d7217612ac859914d124a24fc861851909ae1d6c85e46d788fa44da32ac10108fa1b5c03792590caa44b425684a9225e50e489346558156496409a86d700de4474080847d0caa44342b48475124a24fc83e84ab225204d49788518a0fb040423e86d70156496488e8655221a15a40378475225e1abc23b4655826a11f403c917320fa02bc32a84ab226244ba32ad07d00de449c97880432696072c99690e90a764a2c2278655271944c609a806f0d5e4c1449292dd113a2614082938b059e44c4899d1330eae44e292cc10108fa15c436b5129828e2ec236bc6d722512fd634480af00860a94066925908a11b5e0558101223a1b5c255914b095a456409a847d26ba420c0a3917317e94d76164813500da4d7236bc47d0dad4d7605784d9020a226449d8518a6a7072c8aac62d03ed1b5e36b915a92ab135c9694953a2aa456211fc23f0fea42fa2cec0470a7616744aa895324a64b74a098452a66f14ec22752b9898613d25fad2b9222244f41a88bf50fc245925fac37926ae2fd2988c62d03e949de93b8926a5f301e405152ef8bf2209295cd11122ca2ec43f29356a56f22d431e52b1836a07f2953c07127fd4a2e21b812f015e1364081928aa53f24bc459528b922a113a937c59118a9040e44c88690206052c9de511d82021bc4080911d08fa42ec897857122b5496e2b48bb0a2ab12a48a5511da23a040289dc6830da2261448892caa23b11f488e90af216a44de87586d4a23b1b5c894911b80de4dd236bd2cb12221b5a88ac3550ad63282875c9851e9b4b748a64a918df225ca286c4c3258908de89c87d9226d063629e8bae820302ac080818d046e01ec28690a9216a2a440548051009642cc83a8f4d217632ec2b493529e9b01cc9ae4a91a16a01cc13390bb0d5e1b544c292dd12ce11e4860856921721f8c861450d846e01ec2868267152123f608288fd089d3d26888910f20f601bc05784d917e34cdc082450d846e01ec2868a91a5f214224e8c5731e911436080818d046e01ec055850d13a232ec2b985690a1204d45d5809b028e2fc43638a5501564ac43a387392302422493687e30f7e1d9c97f869d0e362a448a84f49a3021f8c8c14bf1a56245d25a7c6810da527464e8915a9473010c7a649d1826a2eac04d814721064a9c28c893f13121b52286d11100de4dda11fc7e921820d649cd4237846e08fc85a90af020242a40c68c4f04de14322ccc68d08a508de11f810101560634627823724de15c465d8569169e1fe489c423784de44448948bf1026a0b24035826f227a0d4411b88db113a041405781472105) (q (ReplayFast.packedGroup 6 0x515638f84f4a8a7213ca26c74528995146120944f82560b92a26c41f107d51062fc944084ab1b2412a544b87d249520e8c617081a1ec40e8544980fe094aa23c40d0c2e20d2a22c4cb0179510e34f822ea72705749c9543b87ba06fc3c288bd139a50eaa20c85f24a90c8614a832083a3061c41b920903a149ce07c9272845b1a7c116543f8f8a20f2a1ec811101e38a2a1dc70b0bde208aa1bc3f524a950c62f78912a84b1e1491d541f90921d1495054198e8e045c28554138dda09eaa08c15d0a85503e42b940d8f2e20a2a05c72f10695026265810d0179501e38e87130cf54ffe2008832a7f70f6c3c2881ea75f0fcc9d753f781b6034401953f3843209c29f8c4bb125d4fae180833ea7d3173427d53e58d3a50529f1c5590ba613ea9f0c5f9105148ee1ed923b103d4f4e47a88c2a75f17e49d753cf8d8e09529e2c745083e0b9403f82e8a783481c41a53bd860e4ee6293815a929322f44a453af90b64e1a9d5c3e10be64e8e3808820a743086419e539b8a4616129c9c77d067d4e360ae8340a70f1c8492a46339396241c31953818e46038c15c4d2988161034694537f881a20cc9bdd209039d4dde05f8701057148ee91d8324a6eb0d0c9b7c3bf05694d8649689d6a6bb111c2c991cca6af1044174534b8f6220ca99bc31505514c6e98d84e0837f0f5c2f480c902ce06fa98fc11305d14c6e49b88b8a5e3016c95252ed80b208aa975c1810f4a0dda951c24105c54a6e34c822c918b228c462528f80ce123c35e808f25d611e2945c69121514a1634c804f045d4a0e85288cd012149de024910f24924df292dc6971375484e03e9212a4b3054c944523f8d7a08ea916d0a9026e4bda8c1c07f0389460624886af00d200ec9bd517f807604dc97b915ea2fb187441e45998a7e16628bdc03d1369041e03f8106a2ef1ac4966517580aa08ba8b9c3190421452e352914aa237016488d451b8d22146a3bac775061945ae04083671239458e02c86a3067208c28b0c94d0ae9457e34290a8a2bb1a9402e84709e6f223c79b5153921610a28a8c6af092200ec342898e8dfb1bf414849278d0a1aac49390a8a29f04dc048514b80ba50524c7c98f011944f626684509d0b014c0e093a1267a14c41878e8508a544ee4c6888f012144e61988176a26f1aac9c35131a656232a897c05b254544b62729129926e24c2893c6b726fd446e1358699222f0cc4118510f8636443a888c69108a1443e3478216a1e7131437f50f186020dda876cf4d111143ae4949304a1871ad4034803702724bb2860c07b280942fe0a380aca177122436850b9828a02b2237c13b08dd42d626c8c50a16748fc22849c580da2712858c07702820292854c041053e4b62852c0470632085a038c07106a250ba4e2c0af025a2712845c6a30461422694186d4a10f0124241821725064cea841c301082e0dda840c5c10b0d41ee02780a8a0f30fac917507581c6133a7a4c07b0151245e136804f00f6245a79dc699045d3cde4c686d49d77148c9f24eb98bfa210275bc0490d22301418c8e85923e21f410b4e8180ea1af49bf4c058a76114a601c079095602925f8d0eb0da127f60e081f493a31a1436849ad8ad2121c23c49898d224b64924845292af2594493d27b130e1b4248bc6c30d32247412b8231117608ba47ec6a5046122b65d4889d85da2e8244dc3b90571226698d883090eb1a94117474b90ea249a318c62127d9167602780a28aa3012434286d1130e494c93d845125b2133414993588a3b0504051451b8092114c10b8531115913fe358913a89f3019ca1344cf89f2171427f44a98d7a01d4165836c85bf011c99b42d98e461d82166c683278a28e212dd25d09861704282423f8d5e1224982892525ba24fc4c2851a838b0b84084c6c724d9041e170922c82074a1451c409f88320dda006c00d013e42d2080d27725bd027e0818129001a08fc03d80ab013e028c025813b20e9027e081800d047e01ec080847d0156099c131809f21761abc36a898525ba041c85c84af031a42a40848508831b01cc2a84109a17204ec83a812908fa4a3c8588ebd1d72082412d8371285a42940d1874b05be0b640148157217e0d041e5853d063a07144ab8c8e820f0404006823f0156040c13390bb095242cc23e86d5130a4b7408390a900e64dd2083c13b20ea1abc23e930524f214c49d090a50a7e42fc3f790c28207003485a81072152040c85c8569020208fc0848c548207003408084a9216612b485d80ab047e42d4083810908fa040a084d0a900e611f413393752175041e006823f020e3d1486090b50156040408490b90ace3152084c47d095a12a485d81032165041e00690b51d6e3aec11f810108fa02ac1338263014242ec36a898513124b7449f8107217212a485986af25be4c1428e851924f218342f184cf0a4224f2083d0b50b1e12bc284810711324302083d0b10412096c1b8942d214a1d2c9d190be820701eca02846f20e900360558135047e040c133807b280a1b0c12b82bf020212ac256847d01560b3403781070212003484380af09b2010c5f8400d80f6099c3618257057e5014084806f123a0d1c0c6931f20f611d44928927113a4d1c082800d0315063603780af008604147a4889d0ad2249423a410980de06344d6940b08e9041e166806f015608fc081826700f6) (ReplayFast.packedGroup 6 0x1274a5042f99caa125472642df838a06b40d782df1c6e390c72a829f22be127c09d88cf1cb24bcc17c842503ee191c73842df894612447e641c588de52e4747803705be52a436685db0ba217242eb854722fe249c033806300ca3f747b48ec71e2a041c0e2836704f545ee7d4914f1e650b7e01b94b9036206cc94482df22a352a47d442df806e0b7c7e686af26550b7e16f8a389d1f52e40d881b31d264544357806925123a3c01e917aa2a33a0c749914f80d24542237d14f1c9a38dc2378e54a2e701d43a64953815e04b44a9514f9c6e001c0d881b32512390c4938f819cca1d5c7384f5d80b64cf277ecefd0d8e1b147c04efda0661b247bd4dc380d211e26e0c6f925fd12d621f84b49b471ab43694ce9844a0aca591c647086607da4f6c3531645263e334872c85bf247c448914e8447159c9474007800e088c16f8e61009e0ecc1e282b9131e3ee475189ed1fee17242ed84fd09b2319a16fc0070446263c7dc8ea3006a04dc6d18f5100b20b7c80a94ab1fb10b7e7dc8ce91f723bf46e0888b24a6166481487f31dfa3ee480494a305bd370609b808d00d23f626d1d28b11a6223c8a78ce9892e3fda4c7cea3006a0174028805b13da3d447308efd026e263c01a94bb1fb1263e751888b24f64b648af91730d1e40547ca87f52051001e11183b3078a0ae40038ce907660f1415c8223000e368c4c74dbf815e04b40664da3854a0ecc1e282b90bb6172427d94b11ca9348e3ac8e7099d3263c2ed85c900a213f402882a524fd263e2ed85c91c6e014402784fd13da49fa003c0071d26001c8758223131e39d4674848b1d2d33a601a813100d20234445925324f6348c741868b19d1348e01a81b103664a24a5a498f806a263c0448e9f1d2e122c034808d261a222c32586bd24f63a24083826119d327b496c8e82931f04f474b408980d219fc24886af131d001e04494bd0112176c2e484fb000e088c1d983c505723f3415280851a4636dc67484b29a47128c7ea4ce980ba3ce47ea915f11a6223c8a740898bb6172427d8007026e0a9404290eb04460ecc1e282b9035a06bc0448ce91a462f5c0a480f91eba122c6db87670966117425b86471b7e163c6e085ed0c2251d4204840d1b461d146e14f5d80d202140d881b31fe6454424880ab1b6e4a24259408980d204dc26d8a851fe601748a880aa800f04dc11180351eba1a2c85488d3111e52ec34590a911a6223c4678895026e0a9401a8089000e0334a5ec4db1f9952ee03480889ebb43ac15283b3078a0ae42ed81b10b9206cc7ae928909fa49fe5428c669ebb1d647ae4bf589ba2fd24c9c99324fe1142a5cc13d026e3a5aa5bc36726a152d67478689150a1142a59c61128e952c626d8c66a95f1b0c12b48e785ea239c11d54a189463eb2995c06922f702349dd92bc8447088c875c5db0ba214124f6c9ed29423a8a4f6c29f054a3d42111c76f13da0ecc1e282b922f6176c2e484fb036206cc11182a521d62a1426d843f25123db47e6803301561af403a8667042a11b4465847d2655088e0d881b3035e52bc74182a121d62a1421f80330cf2199c337867515a611b43a382230142049aa57ce931d2e06c40d981af040e4a240198e8f150a11fc5728b490e8e1bbc09394ad814212caa53c0a10dde12caa52c3ff085143ae0d881b315fe2c040194a85950a136c26b8e8e950b3a5c26e8fac93db0ecc1e282b922f606c40d98f7721d600cca528fb91fb21af475182071ea20a7c56981ad150a010433394a715fe11b4062847d13da4c340508e60a94f176c2e484faa94b0ecc1e282b9040e3d44751829f0bb6172422284fd29462bfa875c3b3078a0ae48bd8ea30bb6172421f84fd1f7243aca528f50a1d73ddc7ec86bd087e3ee40218665045e43ac80a826d1cc204dc242930ca1d73ddc7ec80750d7a10fc7dc84830d0643ac35e898d21763fda8bdc5db036217240d98209006610fc33284fd22f63a8c7dc8fd90086529c7a8822f04be09847309015026e52ae24e94a98d5e4c32a53c43f1f72529614f8b01294713647fb517b8b92176c21f84fd22f617242ed843f09fa0a8458094a31d1e135c74b54a3887e528a8bdc665087e45ec1528b012947137426d8faca2f73a3c7498e830d1208bc12f82611c6e45ec74f54a185423a0a2dbc5ff07de16da3a5c5670e964e7aa4fc0c90379088e3778275040e00cc111867a97c31c4438d867a97bb2f842cb8bdca93b1a7434d8554a93717949158820a86f2154a1b54998c4a1f2c0cc8586a92f21541fa860728be49543c59486a92b0494959490d91ea2432a49c20b04120b8aa48c191032e00caa47c60f102206a42f38902a91b0ce4a2d548b851a0ba2a44c43f088213d2a43c7190e1e19ea70bc60d0c1e385aa42c5e70185520e261947b09e952062f380c3249e18daa3fc5e7018651f692786388db71b6c257547b8d4244bca0a947981ce0722a3bc5d30b9a161aa3ac1cf28e7499431b5471a40e482c2069447039e1cbc07c850ea8df1884a1a850ea8db148c31085a128d74d0c2c294698f4a06049a240c387ba030c0de5467a37e41ac24291d4a8cb125c24a9072a8c7471c82f84a323a151860888508a8bf0fd4414545d8c0e50daa2dc6a304650bae3e1862310790b9e17583b905cd516608b874705d1515e42487c322ad244e2f186331225))) (q (ReplayFast.packedGroup 6 0x3d41588f331dc21a7446b84710a9a12da73ece89000d018e0428007035a06cc75380631d5604a407780ed1cfa0a4c158891f1d3e4142755c06329523f3273ec4cd1eee39f2031cea7027a3abc445808d00c201a40318eab02863b1a757c13d000e176c0d685d10b92175c0d9925324f63abc8a892d3099a03d414982b112ca52a42a34eaf827a021400385db035a17442e485d703661a7427988d708e203d425b854b05260ac44b285471eae01a43578681011a4eec85d4ea7800e005c02b80551da63a9c26680dd1d5e494c7bb8fa91cfa3ccc778c13d229d3b4e02a8017010a176c2e885c90bae0a4c06d8eaf24f625942a394a9027a4142757ceab1116248c046813d28563f32755c1b3035e01a403380631ed23b1c17081269d4f01540298057035a06bc07981291d4e222c046806900ce01947d48ef11e723da478a8683250652dc7c44ea7a2f6494c34194a91de23ce4941859911fe3e247f087f71fa13a7e43e89649d2744c44b24e8ba2765072744ce7d035a06cc07a82b1015539f62798fac9cf3176c0d685d10b92175c0d985471f5213cc15880f49a8f07143b7807f1cf23b4c6a38e891ed23dec8618f6c9a8f07143b7807f1cf23b4c74f807d00c239d43588d47006e3a4c73e8eaf1d4e45cc97e86811d161f7c7554d47838a018473a808d1112244496482cb038a01843588e7500fe01f47ee8f211a8e25a497e90330fd63e6274fc1c500c239d474f8f73203200dc97d4eaf9d3e39f47448eaf092225a273cc0070eae07143b7807d00fe018400b8e751fd23d4401b8e9f1cfa3a2424886af25fa39e47454f519cea07143b7807f000e1d5c7f48f951ea24ea47b94f958d5e124473a930c9eef1a0c2284a9195224072769ced309223d462458ff29da73f542518fcc9d47015434f82b1045d3a0e0a081c49ccb005c02581c49cc305e41a14e418bb617441a2c0770a0d001e0038ff6826716149b140078266001c7518345078a0ecc15a8147078104ce7328ed31cc2018c09983451ea200ec720808d1d06222c7ca927b221e40a47ec930d0d7240b43ec902e9d073f641a28f51007639947698133261a1ae481687e5205d39c634880491cd34bdc96c4e65868a001c75183c507660ad40a183c18bb606b42e481b301e603b402b84f4868b001c75185db036217240d980551cd23ddc1a283c125123ee427a93151fb204a43b781411cc200f49d443c18bb6174428380771cc239a47bb8fd9068a04f49d643459cca39c423e80071d4601541d983c11fb2122423f8487202a3ee4804826d0d323cec9c49339273208c40718345067d39c60d881b325123ee423f8fd89cd3176c2e88e691cdb01fc2834e698bb6174428380071d4606cc02a85c90bb606c494484f502864c5209cc5af096d001e9e88ed3017e001c7bb807f0389001e09c80071ccb39047304139800e39840338037027239940464007a7a23b4c05f80069ccb222496e914d1fb139062458fd88d6f0b5435b92709c6f185c0e7400780ee001a6a3cfdd1e423dec741900c9a4717cc1f0882097e348342144b239cea2e7a473c1110291224e24590c285bf07149e88e3b00fe0b7c44980611cea398471b82a51a46391c17a8e64912739c416f42f58596224c89342df838a4f4471d8e5100fe391c35e807d1c8238dc73a80251cba0b7c1658e651caa12244b481031cda393436282f50df225cc734868117e10bd60e293d11c76394472e8e55091201fc71b85db078a0ecc0d685c9035e0ae473084fb054a136c6a38db704f212dc591876685bf38ec03f8e471cba394435e807d00c2009411d88d911b6244492992f3130a52ac73082f504f2239c087913905be395435e90bb095228e43408e651c9a39a437c86c512e544e67208e471ca217441dd83c10bae39b41be858d0ae60d646e848e79c760bd403f8e4700c2394435e823b11b64bcca558e6111b249ec8af8e430d3e005c0d681af11ce0a4c9fc823291cf38ec03f8e4700c2394435e88e685eb01fc72380611ca21af411d88db25e652ac730801722720bd2453c8a702d152ae15282f4a7a303e43b75139852644e2947c1ad035e07d289cc29f2886390a765c7c30b0539d673a8ecb297238da741c569251d39e60d881ad00723a0c89c8e789d9739d409d81371ca939d60e2807727a239d409d8ecaa7a304b409a8e96a517012434893d12515528e24194a18d5e4af29e8d24908a14f260838506a6ff49ec4c386cea67b210c4144df98e8e0b920e2c5db0ba2141c0e281b30bb617440d78145024e1d1c2824cfd8bb617445a2c1450a0d21be3978504889f0234445925327a211420e2c007038a113c3dac5db0ba21d54282444f8bb606c40d685c903663a7c72e8ff31faa00dca5c848b087201a49bf87b5053e3d2c103928909ee12cc7da8cfd168a2d24060803300b23be49e4925310de058422747b59d3e39747f98fd529724dfc034848b006e176c0d881ad0b9206cc99e8f4b040e4a2427b84b31f6a33f46db8b49006601641128ef91bf2059c04587b5089d4cf6034848b006e4cf29bfc069091600dc0d881b309b23ed49448f4b267b4f44916532b8c2e4dfa738c75b1ce14bee04692fb224d49fe35a930ca2ff4b440664e8f871a0cfa741c03b006e3a0a493c05929190b7e72a84891ca107160e281b103660b7c944846f85f2) (q (ReplayFast.packedGroup 6 0x12ba98ac0fd039d4c3615d8342a613110428252c987d64b2297ed223261d4bee02b8470a5ef01ec12952f388aa13d2969c0bb05214b2615a92ab86520f2a951c17503911f3e3e7867aa28317f48a0528590920692888c5af22214a0e1fd922aa4e322142145249a16e05743be855aa47f18540e7520d916a39328bdc3f101d60ae28b6c7450ebd454620c83caa283115495c513d830e18540e6513b8ba613d289cc5af02ea444289bc22104f544c62f980c2a22311542ad50eb8cf6430c127837485770efc15d50c38f7e1f2433d50bb8e721cfc33d409f8602027a852c21904f5421e310850aa0a30fac1139033850e0ad239dc73b0e8219ea817c47f2795032e40880ca9d9f186c76742d78d7a0b5a816c48922e51ade03686b6a0530f54a4d5021891e4fba80ec489226d40663489086859b122416650158d5e42ea081c495020513fe24a84fea01b120ca1c4e8f8f3a3a3a7a5c6a11e953c563008f14a0131a046d142f98d1e0be25fac12d17e913e625284f8935b01cc4d6500580fa4ec24c4c049131113c603684f090e7081443942ff840a0bfa142c2030509130621d84c0920310ec48048eb887623aa476c43b11d93e561ee8f949ee7185c7b94f65880e3d927fbc61b27d93fce30d8ed29d3f0fbc74f4e7d87c239f273ac6271ce93f862fb88409fbb01248884fd980ea48fa7eac607286d3f462f593fa9f9b126c9db496780e6259a790c6291e4113be34f84ee8ca31a84328487580ba21d27dfc3e928813ee6303945e9f6b09b49424fb189564e227d4c05d22d93e66206920b240e185c7b981cd0f4a06042c34751883e1d4412292389f2b17c4a4f4f918be210a4914949e9f1305cc0e44e8f860205d47474f818c2e27049059207039e3dee16794469ee710344194f6d87c217cc45a920f03764e4c85b4f6984824cba7b2c61326953d5e3df87c917c13d4630e841b10793d2e234860528f53ce62f680c29e67185c9059207039a0d544194e4d8be23932790c41d024a077278dc60f0c6d3c560ba879d0ab13bf6122874124713be61f581ad01be22ec2e381c881371bb404d4eed8c1a179c31b4ee18e8a212407b4e9b9d3a3a6c2ee41b7833206da769c5f70c9115e62bc81cc9d9f142c2e28648914f02bc01f88a69d8f130c301872b09f53b0e31b8eafa55620ca755c41725453a9e315842110793a7e3cb88269d271d0c07b4e8987d64dbc19e4e8387d60e6410c936f274139f62f981bc9ceb1d3c3e088389ce306f4732c8bd139a20822a4c05b0a924f9272ec72b227d39663a4867a9cab18b40fd4e51910e073a726c0c50379391e38087629c87107c3a2883a9c831e3c33d4e3d8f824f5271dc4210c5603dc41e873d27a9026e06f83f104320e64913827b077e025404d833b02d64c3a67ec421228113be02a82b1046513ae27584ef0bb9301634d8dc0964700f434189b49263050c9b643a187460e84498451ba4a649ec28d465180b619423dac5fd09863aea16bc18d05ae01c2227c1b10366113a17cc31f042d0b8622a84b885bf0d4411e40638f2a20a2006c76f00c6003416f8e5105f2396403f8e47000e395424384a91f010b7e17c8063001a396416f81af0f6a4c9415f8e5505c2391c728848706d90b863da82e121d51ed6031800d02860b7a006ccfd0019175e03b8e82813302647e88fcd09263ea204cc0991f62121c7d64099890211fc7f7400d9cca00343da81c4801b2c8c23e8e6505f2001c2e885d700f6026403b80790b0a2e7c73a93151c7a13cc00681b3035a03b41499315099a166471d4b239cca390405247b5980a001a2ccc6910b310be6721806316461ed400382df11ae0be472686831ca21abc2ed85d11caa42ec4c292dd0a0a141c8a6814305c2391a3dac7b500c63974721cb230bb617441a293a5038938f60d681b3056203b271dcfa91eca15c4761436d80ea0db22ccc0490b312c8e71e80631646391c3da8e5105be11f400384b300ae15c460281431c752c8e72181c5012e02645914e439c86001a71ec0071c7a01ec0e28e438096051c6024e3d8f6a018c16f8e5d1ca21abc104847d000e06c40d681b3096610fc34e805709e600cc23880f500c2153414982b11c7a390c0228e929a8f012434892d895af06c40d98ad515ae00ca602c1ad036603b439180ee85c306cc0d782e100fe049a548c02726111ed63da80068b33114492492d88a97152c9ad88d280c7001c3da806286db1af41b6454b8d224292237cba502ce2e6a031c085000e351c031847d11ae11bc0318d47000e11f446b8fb5092e3fca227c20700aa00ca031c0631a8e152c7da803d000e06b40d98fd500d216647a582b100aa03d454884cd089d1666034854b1f6a39c40298ef915221a44034803d011a4a0c4458f9124a61664602901d0fee4012738c54b1f6a1a4401e81ad03662a440468e7111160a4c929913d01e92a4609e8ff28a97001c0d881ad036610fc34e805709e6235c23880f5262a0a4c15881291e9600ec2a58f73041200cc7ea806100fe02040468ecf1e36222c444927b25ba4b6490b89670d1e40648108efd1521152e01d8129010a019c046888b24f64b64347901d0a9612da73cc13d22761b52031cd47010a001c8758063000200d401e803b007239e43578e7d027a3a24279917b1dda0ac4a468fbf270a2d3a744c1ad0366) (ReplayFast.packedGroup 6 0x508ea1195c4aba3132475d537ba88e103430b937aab9f1ec441b55cd86021e6c3c790ea8f7320643dc55cb8a4616842fe84550aa957269039519102210140d5920b240e38dcae180f91aca09f417455c7832a063c01955c585ce522c1268032ab87101c30b8f7306ae0732ac9c3e32b2657062089548a6b7205c9ad533d80a601541a0528785d20b8c363891c8dfb0fbc3cb933c8c5717f494340bb81761bf207bc607035a517431586f901ed51e630283ed28f156fe29585dca9ef0fb40b894f6ab7b19cc019551b840e083419e4b6b8832546a5b3cb6716d600caaddc79d264d56b63ce86012b5945d6adb9175067556e64e08820a5d7185c206920b240e4baaa1fc41b287d56de19d86a3067d56d63be880aab671e942c655b188320dd2ac0c4c30a161ce4ac055af8e0221028a8c30122a1568e1d593149b4b3694ad18ddcab5b05d4acc43ab918e0eaaad5c29b11c556a619e869f276d569e139827b00f649b2ad2c435082607d2ad0c6032b41568e17882ef1b65568638f882cab3f1c0475c559d80fa0672acdc16f28f50ea6201920711e60ea46b255998b464842acbc6eb10154c9699280172665565690c90b6ab2710ac64082ef18d956462fe84f4ab1f1e6c3c790baab1b1df4a5b558b8c524fb2ac4c4152989561e44189d6a96f52dc8985585882a214421a55838dda1d9aaabc8bd2aad55f620a957cab03142c39f867b17c21a8427a557f8baa171c2ab557d90a25312abdc8b30816482c98a55798d92200aabbd22908514bf629085798c2a15e20ebc1d7032a063c97e557587d60adc19c81c88c57204c75380f70c561b14a7c557385620722ab8ca9124d955be40983eb25920ad42e48333105955561f583292aa955b6238915d00ae0acaab5c3eb044a5472a96d52d10051f3e313883f107a1d243e754e98f4a0604a74556990ba1c843af5567818a06e2ab2c0d5017954be1f08e4caa331cbca2349fd87c2486a215d52f2a3210aca8c841307720edc1f5812913fa315aab1c7230ec5558629487bd0f1e4f42aafd40727634ec433d555d898655124fec21913f9539e206861729ce511aaadc48320c148262069208aa97170c0e45519aa32552c6585535817e54d2aa5d54b2ab30e5462b4e7187c217cc7385557939a208aaaac2ad0795554e4e09551a40e3d92aa5d5192a9632c2aa7d47b0ca93d062e08f40aa9b1d64284554b87d655264318434aa8f01e40ce55458c421412aa1c8b51cf94dbe310936eaa830f2c2ec80bcaa7f274c7b2553d8e5e1422a9dc077014600640934e598c4e39d472c883eaa7318542068f65030e539aa9bc32b079554d64418e7caa670fac1128171067554c603c81a2aa5f5464658552d8f4a20da904c28705c648e407c872f241238daa95c24f05c954a603d891caa4f4f4c1b049fd867627f4913532184f609cc03d9320821301ec0844e8580923a12904d209288d54662129518aa4b1f1475355238a724682a90c12903f54be69a892f8aa3f0a1c93350518e3a4142a8cc1292a320a1c0fd9267883a499aa8ec0e50565546e3e5819906ed54661788c80a547180495155178e864a82a8ac5ef09b62082a89c08128dd54460759440aa1f4a042c2550d8842542e42494c4a99304a40fe48bb8602535445d881729911f4e0ae87d2a7c717f49f15509877e0d0aa83c3d5103d54163cb950390aa3ee22dec5bd1065499e3a39266aa031c8442a8e9ea9df1cbca7743a9875220c2a64c3011176105c40c90ea9c835324720834085770fac15d833aa9ff086415b54fd8dd612daa7dc723056d38ee07b87371c754dbe9b78584a9f3488c0bf54f7843e0ceaa7ac0bf037953163a194c4a9e7189c9f6513f8e3e44faa78c3d31c9953be07c93eca9db49c44ec54eb8a26111c27154e99ee6539e90481cca5d73dcc97581cca9c718a43a394e2a9cb1bb43af54e3824a4fb2a70c20d2759537e143841f0e8a390c2ed86c9247153763a280f6a9b7093c91c54d188025342939d44724e638da9f4c5c127d153661db833aa9af206414583caa9ab0fac113879b067918c639780f90c614c5630b9314a9a71cbc3b054d193822734a67cf3324e1533603b80a6a9971f14a1c538981d64e22a64c227298f1e6c1a054c58c4e20fa950c849254151ee090947aa9871bb410c8272a98317cc41054bf85f635921d4c3a905a20d72a5ec409039d508e0919422a43b06c4181921ca97717cc1f094b703754fe608f93f8a97346648918351235551e60b89478a96f48dc85b54b58e461d72a58c77d103d52ae300922284af020412b54a982d605c401953a188360c043758849255e4a843e293a10faa1cdc39e8ea706ea0ddc54892ff0062067a979c5fd25e5527e22a84cea64f0fb4993549b8a7e450aa46c17503f951ee08d8032a8bf16a42c454418c0a2102a1cc627107942f61df83b1078a42f2a1bccd5030e30fa9fdc3bf07620cf29fcc11900654f56220850ea7a30c143bd53b7867a0cfc02c822ea55f0c143c792ae854f1f0c15353b189921bfa9d6c30300654e863cd8802a72717f422a913b0aa939961ef85f31cca44c29c4c60503914e1675183428fa71df41a147cf8fa61f3a9b7c5d30a09176e172936d05d10f062e485db078213ea85ed231217a0f2a6d2c2f105e636929b6c07f12394d8e23884b8a6b70c141e5534b887e))))) (q (q (q (ReplayFast.packedGroup 6 0xcc4b5f43398bca179c2f18d04824f17942f18c068033155c19c8554802f006400b8126adb32f3c6aa82f11aed5b5e1f5833e9a1317942f385e11a115b5608a81f6ada7082413856d1916a3e52542d1d323d612448344007950a001a9bac3eb26e94ff69fe8504ad9f0aacb2256cd8d3a11a297dc69d25f55b2e1bf8428ad435ad4b504d159a2a345a675c3d307a20f546755473a4ca0732955c61128e60732196c32d25555b263068636aa13074c0ad4bd18a2e14445e8530d87d6015c02d930ca6334c6415b82b500a65422b63c4af0d3a1cb2b62c62d03f95b0e5ef82ed17ad34ce2f285e31a655b062888912979b1794a834bcb97962f32b5fc9cf0666156a708c5e50bc63842b5ec3ed035a4eb691893ad07955aee4838638ad7304c409a90689b3f367c6ef89131bb12f366a98bcd1a855ade3919510ad6b52cca3a8409080a3732b50d6a11a2d5ace1768c2e97bb0bb41798bdcad63483ca1856af8c220ffc72856ad806e04dc044467187da06b433892d326b55aae20494b29bc7145c28a8de2ad5314546c04bcd85de2f32715c5e50bc6178471556a781be07eab52c1c90066170c0ad56a385da311ab50d4751a2b34541768d12a8eb18441ff9474a773074ca3d830327715a7e1788c4697975a6c5e58ba2ad3b1714282569b85e20bcc62e56998c1a15d24fccb0f15f20bbc4fc4bcb85da2f2ab4bcc6318ee0bbc5d45695abe64bd489e55e78f1a579ab2bc4c301c64a52b0ac5ff2c290c860d48167064257ca9a0c1eb176508b643a822d2682133aa60c3e1116a483c73e94c1017e595ab49c241022e0b8ab48d233104153e6349869b100523360d688cca86f50dc65148cd8c0e53e22a5c03d0a950e3e04788cd25b10c361c7839506195a36b2c968d0cf55a3e0e384f5264556761c9824102563aaaa92c69f046500a6014959caa3b086ca8e40f7884206b440a83f5246203da1b7c4212a4a0bac0d1415786de055a014c0290046049ab46ca91005a049ab45c7270eef1e4c413415782ae1ddc186568985fa0d7e202835e99c706a40d58ce2ad0f170c9a149d5830e27529c4c3f127113e2630083f101ca3e22b42c72f2b9f101cae7531588164c52b41c62526f157fe20b95fead031f2c0cf562f881e58baafac3e92be959fe17e8324acfb0fa4031567b824a07eab3cc059056559de3108f98aceb04a421281faac630c1cb1845bda40e20442de83a8ace70f54410566b8f7a59aab38c7bd0a52160ab37c77d100159b63de87c7280d59ae3e38be0acd315f43eb435b85820d6ab33c4470a81599613f83d711c545ee391917aacc709cc0848764acc30f6c411565f8cc21a7cad3565d8b1a16cab18c3931ed157d62079630a9d3099c4044e5d882e090420686171ed253a41ba490d87e639721aec2fd07f657bc486835ca43757d490d565b843a09ca192c3d9064a57cab2cc02b004a049ab14c7c32c51595e38082b6acab0bf445847798ef214ac1865653870257baafec41107ca57f2b28c6ed0e4221543af52098482105c904432385fa0c8ab27c241082e48e2b26c40129d914b6296877aac971f8c3f7877aac9358dc41a5647826241b29c8d39104e14d763d8935cac8b205c18583caac8712ec2ee5273a416481c93942e18de216bc17055cf8c26573ab20c7010efa208ab06d21b216e0574b06563f916a57cab1ed5f3246e3f42b1dc7230ecd58e63129628ac6f0f844e989d92c6b23c49385633840e0824139563190b258be1c8843480c717fc031561d90b25872192c167064958b610d80e9056d58ae431961cac53168c9bc5627938222cc1ec921b062e42dab12c3a91381588e1ac8f72ac431c7c4124e0987f6100470447258c061c92a2dc27328b609e2b0fc4112c3b0e6c21a47258e4a1e4c412561b881e0e3c21a56198c061c7c42056178a42150ab0ac7951049584e4228e92ac231bc413c544f882e09041c79611118e275c7b994470f4a1cbca275611871e103430b8e37039a03e40c095ebabd63aaab07c41b0f8a213441e560d8efa5662a65c41b299557ae1df8f68ab3f2124a9248f187c257aa16dc0bf2b3d02ee16d80ba864322cc45b8d6511e20c82a2dc04f28b5582e2d7880a93ab101c3d889d51ec9582642894dcac0f0ad402a96058d3208c2b01c3092c031e348b355ffa416481c97583bf24e557f6143923513a6230493955fb8e021d9aafcc701099d497e92f85d3258957de90d91492beb0c7c85b47998f32202aaf9c3d90bda059c0dd54258be6059ca1255f1921657be1fd8428a46b0f842f988b5241e48d2939c40d24e544f6202913ca46b39f491a8820abdb22d40dd48fd80ba23f2af5c8b5241e486c9e9c31d216d0d7e0c3861506be4f4c0e65241882210d2192d241064957a600d80230145579e3cc867aabcb17cc1f095571cf9422e15c82b500aa422aaf1c7c70d954e160e09384abc31a1410b55df867e016419e5175838245d2aeec02d003e03b2799c4071e6622caaedc617081a0732aecc40d1e6538de2068e3689fb17f427e85d30ab9575e3a393ecaab3130c3a9850aa71b1df49c6550f8c42543a215d5590855575609295d4ab271cbc07c82e6aab35564ac955d58e8e0b9a92fc45524bd08a60b88229068155e636c9578ab27564c215c42b18da0bcc65854eda9da20d2ae9c6d90ec95716105820905c9) (q (ReplayFast.packedGroup 6 0x3b0eb5c90d89d3b5b6470bd6a920b65ab483746718c5202ec31686711c2e3a74431879d0ffa4cfc8fe9281291a3abeb6d855c9d3b19c405d862d10c64a0478a81fc9c2f19c437581389bc7174c2e285588ce302ec17b867098030fbc41646718ce25bba5e5d6bb13ad281675786388ce3281433886ed226e09e405d862d179630042d99561036e367e3b08f3f0e7e1ce4ab84c01940a19c4376827b043e44dc31480bb267e11c42594bdda78225aa5e8c63724a215da5e5ca050dda19c413d84b722962f2c26196e6979719c450286ed2da644dc25b83ed10aa218c31481af017621247158e170e5e1d1c39c85070882132cac790bb0522201cab0935b0f4a0fe45e880cb1b3e2f2cb7e4bd19bc630045e896c30c1e14447618bdd17ed385e5028db58dda1d826cfc5b512d6481c74e8e171d86367c60082ef1b693a765e58bd78c1e4ffa5e5cc0105e20bcc6d34a0590c618b40fe88630ce218a405d83ed179628125e7c4cb0a0d2f2e37187ed0eb24edc9ea830517ad2b761db83ad0679281679f8bca911b0fb400e95df04521c4618290ba8ce30e6443197170ff61d820ecc5e30bc2330a05dc62d0e221d5c3a3873f0e7202ec0ec8a050ce2223474482272d1a0c1499381f4911b18b44464a0590c618b405d87110eae0fac4fc81d9140a07f24fbcc0713ed28160ba86011f124ee4221843f0f3a15720ecc86303b105560aa817883b35b1442a871103b21d6405d87572a2238ac50287110eb202ec85287572a222f3c15d83eb13f21cbc424862d1412563cb764a0995ba5c4c5784a05896e12cc3f7915d1d1127e610396e893ef0fac98c41d98c5a07ec05d83eb0e22140c39c873f0e8e1d5c424862d03b2074c1c687e50ffa07f42c494fd2a220aec23589f9078e0ad489589f70ffa0e649c28e5b027a3fc24fcc62d03fa544415d846b03a61ff43f285890fe20e340ec8121023606bc1f592c92462070c9ba82ab225627e44fbca05141227dc50089fb26ba285a4fcc7fd07324e1482247918c0e20b205dc0bb2e2a1c4428087570c5a218c3ce81fb023604840fe8175254656ec1a0933d2d1e0c0c94446718f421e44b4640bb8c5a218c0fd88630c5a07f443197150e2214043ab862d07da02eca3c96e70c0a10fcb7687ef29fa520a05dc1d90e221d1c33883ed10c65c5405d87590eae18b4b8c96d304f209ec10f91372306457499190bb06022dac8a884b313f216cc74e571990c61c44b8bc74717955c5621987110e8e0e645e557138802032a98bd33d262d5c462e785d90a095c3e2f285e31b1d1c4643187111ca95c3631093088e23048408d8629035e5c34388862d03b2218c3ce81fd07da56ec30092a3077e0f0c99e922327594a8e1f692a2ab37081c10582b2a773566c9dc570d8c5a5c344465151835e45427c8c3dd1f215c3621987110c5a07f4314930903b2048408d81af0ffa0fb495181751e2a1e743fd85d50a4e156c3b092310066117446b570ba9c20cf2b84ca010a2227ea9c2d6d90b2e314a388c8630c5a07ec43187110c5a4e1439196cfaa2207f2b4ec7ef067d44ae11382070242046c0d783eb225651ecb67867aa70b074c090811b0c52218c388969d0c5a4c24b8487612d9a4e14852862d03fa5b340e9812102360facb85805f29c20cec51294a8a70b218c1f583990fe207f4b85805f29c24e14159820b2255017e0b880e500bd5c2e1038ea3044a44aab84c8630ff61fb43ad8e89044a5bb2b83c05728295c063078638ade30f4c0de56a9ad52472424291dcadd3082c15a56ad8906418ab54c491093a46dab52c5e50bc22e024c7c69f0e591c46b4e862d0e22263aa7bd14b099d4b4e2cb8bae8e23130c43181fd03f651e430286292e024c243b0812128f2046ca7081d303b2049430283ed0e224f94969925d2d7a07042ea815b28f6081cb78833aa76316545d84e9d9d3a5a6c5ee89f0a2570fb4a5494e12d49263e89583990dda218c31681fb03a60484092862910aa4c24a7b82790ec2263c936512b90c618b4b744bd78db21b8c3f6875b276e08341df93b097ab1c040064bd197ae14445ea4bcf97a25aa45e750a1939e11a489586a106813a767e98e9d1cb6402cb5690068387070c91194a8a08b4114834813721415c1634a86990679411609e813b20895b0eb618bf89bc714546f1851705de36dab81c60f12255c063ad84f52dff1a5ca0a56ed83f60484b7656fd995a164465756fb99a2164466b56f98bca178466854f783f607640fe839906020ddca7b87d92dd95a76b4e86ef0c5a0e64431827904f601fc10f84b3096e10fc3f796edadda07f2600cbdb17ce0bb46004d038bce178c2f08d02ad3b53f437587fd0fde12ccb7c969ca61b017498656f987d61d8416c869d2ada45749fd569d8dd612cca7e87ef0ffa218c43a834100b618b43b0869d2d3a11c2b7bcd5b2d56347ab4ec4c30a0a18a40fd4d498b825a72689cd411a9a3524a9c8d12adeb183c76142bb82e20394112805f05761fc498656f38c0613d2b78c7f106855bbe316886303f95bb6b75811b03f55bae1f694e1067e0cf410394a8add307ec0928bcaadcf181427a56e5881a101465356e3a85a160ab70c40925555b7e103820904ed5b761ee83e118dd5b4e10396d2adb7273c1a056bf81ba00ca33ac6670cea1cb24c7c661131d00664e78018980f) (ReplayFast.packedGroup 6 0xfb4a5494e1068504e6041838d1092020c1bf816f003205d43168139017e07dca8f80e310aa0e6419c8c4d1af2070c608421f9952165c6564175803205d408a82f701061fec1cc885502de212479f87610e5e0dfc6a18c4d0c1e11dc67594ec83870f4c9c241758c5a07dc0b7c433010504ae0d8964481070064424808307d604ac39787570eb21d1c4fc90a502de06b406f951103be052495182b7057203e4088810d0a0645741e384b30386531c42a81752e1e17420b7c855010600640958759214a0fac3ab89f90e721cfc39788490c5a218c09c80bf01c6036c19c816f004e008c0ba958f02ba05e474481f7044e0aac19581af0cf6459c9ad87a507f230440dc88b3240e34520b7c0190106218c316813901c60ce405f884902561d6485287570e5e087c2c7816f096a28220b7c58f214a034406d80e307d627e49fb817529c205bca6a9363298d087e42487470e5e223462d412b8032020c10f80df04b61d6c09586072aea3002095c25b0032020c10f80df0292044408b875b29fe52bc1f582b9077e0adc1129511021a03e495181df03d6212471587f90fc21fb4375812b2dd60cfc934844326124a343058b4d0c6e5ad44b58ab515a25544562425b8032020c10f80df0292043408892a30ec2429416c871304b6163c28094c726963902280c3eb2aee35240e4425b81061c8400c80df254638ac38090a50292045c07c81df03d6212468f96f70c6e11dc4b694b3241e345cb398d1c843f0064431862d0272050c2844139adaa0522041c85504b61d1c3ac87570e5e006442480832dbe09e489b827b043e04e407c81150222043428085032306367c1f68d4d1d1e110c21f96e7096638ac2e8858f1afd367e00c81150c5a366643181f69aff2d343e585829a9b0c0439c958f2186301e85d852d006517462e88b212d562b422e8cbdd081a0c162058ab08273006412d875901065b7c89b85d107da05240e0884903d60c149dc862101c2077c13d821f04f21d1c940813908da301c78a8d4d2762385a182d58f21760c1419f4d4d96ae2d245888b3516b62aec57e943119df0ff47c04c078eb21d5c3f787e3067e4f441808d9e8ba3096c00c814901061d6413d821f226e5b7c31685d127f922363078bdd0c6e1004205896d1bbe550c67745d18e8e02e43ab83e3085a223407a91fd267e52242e88c06911b00b40d98c06810718b4431825b0eb200640418d4d022a044408681f7096e12cc1f687ef087e21d4446970a9a9b020c12d8759003205246cc8d4d0382038409cc139209212ca6a6c25b0c5a218c00c81491b324ff223bc4010816354a041c86304b61d1c3ab8019109218b404180f9022a140428194bd03ee11dc71594c72679350e6bf8d4d05da356a5eec60f17ba18da68ac83118b5020e12d862d1092218c00c81491b321d1c05c872f23fa4a049fe83ed03be070406780e122ea08341db83c306024f3cb878a092d7a563c0418eaf0302531c6a18d151af24aaa9fec1f70c524cfca4685069afb18849fe4d7988020ff41fd8dd69a8735fc6be8d431aee35e430796c0aae718a408a93eca98f314c2cb8c4ea5931994339872c84b72154431862d0032142408a81f71a920fb40a181c902e205aca5e810d02224b24a7e9573298e4f943cd825b0e5a19d4ade557390c618b400c8509022a07dc6a483ed028607240b894bd021a044408b80f925921d844209572aaef19b433794a8aae70fb471594fd0dda1b8c3f696eb276e110c180926b251a2d34b505571867a557e897833aaa370f7c40f52c990c64b2400c85090c5a21543f794c79a9204340888115028607dc1f681c92a3652a421f86650ce6096c39654bd82864a8c0fb548d899603d2a41c3dd03794f561fc83caa67b347cb7b863712d651c468a4d99803e0074ac7933c9a3f183c3088d1e94132b8c5728511141135d6a238d75227a36629dcc4410a0d2d4ea689430969b4ec45a9859116992cae5a98b2b16b654e455d53b18b2a165c5bd5385aaee06f29bac6972e0d34ee30786110c1a34ea9aec6a108e14c8e07e96aaa633183c3088bc8a5c31844970530da46e50c2902cf6d1cfa0efc90252fb81fa52f2676cdc92a5e33b2821c131025a04d48214e419c8212e2969c5cf0bb2142a946c6210b0905d61f589f92b1e05d2820c13d02764102895d4730c7141268ae94c708e13a7630888b3116a482c4b68d93839e04d431c4019803218b4946447787da130c302948309ea21048a58476980f4d6c85d44f389e64bea4fbd3b117551c469698baa8ce3165c2888cc281773d142c14019817618a433883eb22561d5c39f873913f200643fe87ef0fc63a2411392810a0e4f44220867a82eb0fac4fc8e89067e089c3884019a25619c43ab8629017618b4a7e8d930f3a05d4744933f23fa4a0400c41758f3a218c3ab96cf13ee301c0ba4d93817619c489594fd10c60fac3ab89f90e8e1d643149049214a4cfc28390a10882494474e90bb2ac2364a824c0bb0ce244aca7e83eb0eae27e439c873f0eb218a43f887e5267e4a04283928927a21104928867a9d875ae4761813d20914b263fc87609b27364c6c185911b09364e2cb85951b2549463cd925082eb05d49ba5289a61a11aa928c2270d4d454633d828b2abd44ae05d8508a08b0fac19895729c831c741f592fb22ba11c4acd805b1c81))) (q (ReplayFast.packedGroup 6 0x113268bd38b169e40aa601c6af0d623daa600cfd71f6e121472f49b98d061a047e0467587d219d2053c07b04c6029a036c06d1371269e43183972481249635f86c704e9245e29c868d0f1123de2b386b90f6d236e35886d288f701cc2b9847a91a711fc26b8689260a000422848d19e3620acaf748a987de17e4a074897916a483c4838769937a42da32bc4c324850e3e150838e8c9701e49d940038dda000a255c041053e36fc17a88970c96234c85442f589e236fc44a88da80071f843f380030956014432b876905ea477a3b4c48f0942476a32bd07120da121c83344ab8fce1f84045c4ab0115000e3f087e70006195c8ef87e10fce000c32b876909421f848ed47698fc2419a32bc657090e123c8364657a0e20bd624591f080071f9c3f0800305ea12ae6ba84871afd11d607084ce85eb000c3f387e1011746ec8ef84931afd000e371847d282a11b4001808b015a0bd4391965685eb1f843ed91e90dc61b042369415087e01947da916506361a3c84f80410bfa14c488788d1134e1e243b480a9004a2a445f084c509f5022e23e90be800711f485f87e10fce1b04371847d08da000c851808b087e11d48cd807509561d5439191f91f6a0bd414f9178895711f4371846d1d72505223ac20900f654a431787bf1eae1cec3b1408b8252533409690dc800711f4243837b0fd21b043f091230ad2000c1a395292971000e3f087db0fd21b8c045912323ee0194039900120060e0c47c88f724f624444548259031646640018917221e02aa045c30f04623002032c0650fd21f843f391ad234e121c8d5406581161fa43ed87e123661f9c371806520aa01447d884ab282a469c23a912100f2195c13682672292462434780a5124a054c60190932152232c48892dd22e2246c1a385612a61300e8d381410ae24332492c5fd23664404956959905f2149c0d188cb068e24448b8465780f212ac9da447588ea1f843f4808b00ca41548d387e7235a1f6c8d984ab1f62133402885690cae02a403d91891236249449f85192355195e2b4826d04ce45248c4868f0d7a246c491892b24f60a5c85484f1212642c486644758fc21fa4045806520aa469c3f391ad095601440949365231201d435e8475224206344958297014a01dc11d82c9219911d6094808b0fc21fa4032905500a2300a032c7e70fc21fa48d686572242469c2b480651a2e4f6423a4d178fc21fa468b46578fd21f848d387e10fd2347c32b91889a3f1bb47a246578fd21f8487686571256453201bc0372805195e35e82970cae25d4866465780fa0a5c0e98069284e45c4880834724d1022e3f487e10cae41540458d17827a46aa045c7e10fd246843f391ad0fb646cc32b90551f9a247c448803d1a2e022c03491a69327019c04646579a2e1fa43ed87e12366468434687e7235a347c8d586572126136409d93070899246e35e93028b3b05142ce46578fc21fa468b87db236646843f391ad0096195c8d7891b229201249be89151b3e099c4c94d9fa366246c8a4804926fa24548608993a3123d348d3491b84da3a8a32bc7e10fd246ac68b87db2366468434687e7235a347c26b844d1232246c4c889a713261c3432b8789061e367c8a4826d2c09367e3f087db0fd21f9c8d68d1f2342345c4c4899385260a847da914892b71374021899312b5345e3f487e123421f9c68b4d958926121c8dd4d7fa38e12048ed4d75a39e11fc8f84d4da602085a6a1c9d3241e348a69ec5911dd9347ea9191b29a3b183c5e593fe9a2f46b424991aa9a2b17d42aa4d138ba617142aa45cb8b96192256ec3e315ba10d2502c60f1409301e2fe8554980302ac8fb831b23552d361dc843496570fa4413487590ae3ee233ac85f1051140e2fa859f242112e605f95f8865b27f497a81cc8653183c1ea84010c7225ac4b68977240e483c44293ff103e10a43d2877d06fe201a15dc85928950aae3cb8c0084b71c7c09c417587d2217489f416f90b259f209cc8552c2903662f38b9a81730f640dd408380fe52ba02fc40b2de9006600c8139010621240b788550fe21fec3fe805f0eae05d40a1874701be02e407080d907320e349e7837f07da06b40e081df08464d6c12d8343041a53f43a3872f05561884ad693b908d61a9c85d42ab9a7631346288d131af20f4421489091216482c903920f106a35d4a188d3c84b721d419684b90ab638aca6396a11fe23dc480384ff1f6505d602f87570e8e1cbc04187fd0fca0e343fd83990fe221540b7801902720fb44248149254603e408881150a06043425b817504b60aecacd82b7044e0ca460384430ba2160c5a6425b81f24a8ca6396a082eb177c4208e2a80bf020c3fd83990fe2215400c81390ec2017c06f80d9019e038475186750a12044412d405f81061fec00c87610ffa1f941c687f110aa05bc09c83ed109205249518111022a043408b84231a2a1c8cacd8d1705660efc1a1805f269652a202fd6cd00be05d4018819d0b120aac5954d17835a55542e390449a2b0e341cc80f929fa4a8ca6396a10bc217946ca4ab58be2559a504c38d274122361cc94c28dd31e7489c46e180764082296c3f32d1514061f68e8e85f3011417c430b861614b225ac3c5001a1c041d982b8854701d415144778c2e51c21a6c6e10dd10cae03a834c855712e4221928d169a385a12dd2c902eb) (q (ReplayFast.packedGroup 6 0x24ac4488dd50121023e0478d1f0d524f5a047c03704c215340348fb7007a023c44492dd111601a498286b91aea408a445c0690a9a00dc1308fb7007a023c44492dd1116494c8038fcd22de407c81187d9204915c6266872c8a9b12444d586d489f348f4720405d902e205436483710fad00de01b85710476392402e8f6716463daa02ec0371ed6017411d80371c92367c2b8826b00d213e425b8f6f027a08fa27ccf6f0fee3dfc340849100d2347c02e901d202a04f47be8985131a1b1496e888f1f06259c0468f0d00723b9c198854d265100de2b8823b006e162c01b823b0ae213e44c28e5300ea22622c5d2e91cad13e62b886d5006e08ec6cf85710d621b3c3408e6b0fee019e72b849f1cb500de2b8803709f21244033858a89f300dc488898511be223c46c92530ae21ac46cf88171026385c74486a511aa0ccc3d185530fe23f4c27c8f0691ab1b3c46a84a30da93a2674489b90d621b3a744c81710260ccc35187a30a621fc47e58e418d0612749df4e17806e24444c285710d62367c3fb86cf0d023f8a01bc571006e128c47fc4911f9d00de2b88d9f006e23fc3f88fcb007a385a47fc571006e390447f8037130a3d347d54e419372236a70bc683102e204c19986a30f4614c4229923d11b500de0338571224e00dc73c8ffa9beb1b449dd8992806f15c436a857100ce4f2c68f86c525963b247f28fcf26d204f478b8f3700fa019c01b808d1d2a00e405b92591de530066fa8fb68ae3367c1358f750476397c2b88f1d1802381e7eb8dd389163fd2600c26b1fae25a46e990228ae3367c1c9826b0476397c2b88c009beb125c7fa4dd78ffa401a600ce5f1f6e3dd47eb8c01007a4ea46eac13d1fe9374e3f290248ae33dd47eb80671ba63a847fa848b006e15c44448ed125ba246c2b093e69ba73f5c02e843f040e3fd409e848b0ae23b4403e80b70066054c77d80392751367e11d86ed04f135d63f19024968b125c7e749ab892201a49e548ff80ce263444788fe9303137422848ff893a4dc244cd2dd28551ede7e584851ce50e161a983591e210cae3d88fa31f060d44793425984b2396c7e984851f65096612c8e4f091e3eaa12cc4810936394a11dc25f04d208ec1c28d75065626b423e87b71a3e452c9b9854d04b23e2c7b58d9f1e2d09663db9373091223543628c030fc61b3c4c2891104b23d8c7cd8899224d09667c2807504b2449c79147b79302120c47f432b9aea0e1411d847d04d2097c1368b451afe173c2ea858d22964dcc298854d06563e8c7c18f271e0a4d3481b432b876a0f0c19f8c03077a0dcc3db8f631e223e2c7758f9f029a0caa3dbcc030f6e3c347b58ee71efe0d542b9831d1be91ede1a987b71e4a3b7c78b8681063a1dac4d591708f6f4a9c46e89630f6e15cc6cfcfe3269a3bca3dbc35310264d247038df50f6e1e047814b45980611f46938b451fa6452c7c58f6b1e2e3f942b593491de6154c4034d75870a08ec13489ad08fa013c6bf914b25ae15346ba4d7f9afe122424a8faa9aff3f3c2418fae9aeb11f402783c7076a0f0c352846d26e60cfc9c082329a4f349c241848d1f65349e7e984991f5526b64d68b45891a12247f849ad9fa6127c7e749818fc63fb247fc7e31f9523563408ffc870b08ec1c2847d009e01e423dc5d90b9e109e5a280a4870b09b412f8f751fae1af41348f93047611f402783c70b9e0ef4409881507860dcc78e825906a2237c494834905c63b440ee82c91a4e37546eb840d070a40942138dd30bca23542c7847b2de923562f29007090e0ca2213c6471fea26b4803438584da097c7ba82691f263c741a88fd704b2237447d8384869301dc9cb423b84da08ec7eb823b04da0d2412f8f4d1ee908ee1a492dd122209a411d842711aa453478b48d58d6201c48a68f8a884f097c11d834925ba3c346018f6b00e64c1211dc25f18060d24488842711aa4b2c11d942f057e23fc96e8911224e50bc1a3823b057e4b2c2ec88170b9e171c40a85d513021f5c362836d1da926062b0847906da3b2247fc34704d223fc1b68ec091ff0d24488809306da3b6246ac42704be0d2496e93051ed5109e6ba800104be0d2436a898724a624444c080751b3e235447f82cb1fbe1b1468f8fab1eee109c266895514723f6c74a82b126b123fe11c834706d923561e38817077a205415f82e504721b141a38d1f0fae3eac2be868308a63f4c29888ff26fa3bcc46a8fe29303097c6ba826d06921b544c3925325ba0f1c1de898105ca3dac0378ebf00f2013c0a280a50d8a347c7b38f6b00de3afc0008819102e205410384af084e15f44aa87d7200a3de4018869f218526067b5806f1d7e05146bf89809aeb097c134834925ba24446ba8d9f1ed601bc75f4d9fa59601d47644d75913235d415f8d9f00ea08e41a98fe49b3f0f0c1de83751ed6074c0d08d7f8ac24b7a6bac3c3077a0dd41b648999f1601d47b144279ede01d47e7436d828a260a1a4c98504d2097c13686d51f263dd47eb93a704da097c4c286d51eea24547eb836d04da408c7eb825f1eea38cc1348f931032205c1da83bd102a081c16582c70582406c362936b25523fd478e834706921f5cb15857d200e347c7db84af084e19ec34f86a3202e113480f4427901a205459a8b5b084e226268fc819102e081c21f86a50cf51136343853909ae) (ReplayFast.packedGroup 6 0xdc09886cd095e360c29d853f201d04c6010815d011a55fc35c822b006e1d2c47f853f1b062b9c25884af111612a2046c0210d7208ac01b808d026213e43a588ff0d1a14fc6c18ae71116405c254859c911700dc40c8817040e3a8c34f82591d411d2e01b90b489f31abc081802102621abc115949b11fd04c63f787f3204a0b3481880371d463ac2046c02102ba171c2ea855d0b9e17642828207102e00dc11586a30b5e2b8c85d40218d7208ac01b85c70baa26cc8b1888b0aaa008404684d909f1023601080371366458c2ea85c71116155435c822b011a00dc098853104561d2c7518ea10d5e49e468f474ba02e1abc3a548ff806e40ac7518eac826314c401b91630262254c47f859d1d461a348154953845600dc2568c4e8b3b08ac01b88ff1d46398c034803d277e04f49e34131845600dc046c4d709f1008601b89b322c617542e3888b0aaa14c402c86b904560f0c7fe868d00423fd488d9605136a4c9c7fc84f909ba3a644c08e5700d200f49df891f112202340948131262e3b3227cc5af1b0100864d9888b0d7214c427c8ff90d5e00dc8b18ffd0d1a016411586d1130e494c9df89530042395a27cc03722c63ff4115859d1cae13e49ee488b93661ae4115888b1386395c034803d13d63a6468b8ff52946263444794029a2f00dc8b18ffd0456206440b82070d3226d47fc84dd15d22b7e572825893d700dc8b18ffd0d1a1ae41158ea31ff227ac5748adf09612ba66c185391fe22b7e3fc900293d710e44098ff509661abc6c18adf1b123604368877f0e0648024e1c88b13661ae401b91631ffa08ac4c08ff10a72360c37584ae9303167401b916300b208ac1e383b513023fd479d84ad217e0ae24c0cff91ffa1a343578d17130e494c4a980219d32051c051802127bd254e02189808b3b00dc8b18ffd0d1a3a8c74c89b51fea16747fd875720051676115803722e6254c7b78ecd00f616724dac75b2005222e01b89b322c62ba426b84d9111626d425487552e2112a634c822b006e206440b82072056270c33d86c30d7e3de4254902693872b8c57384ad0a72402a4dac059006e3cec34c822b1032205c10388ff1d46398c01e813d24fe409c35f867b006227ac06f817891ff08ac71c8ea5007a1d5409e927f1d51222e26c84d7006e08ac4458d830892112c47f89b51d4238e4034902f294526d601b8ea3202e26d473148ff806e192c85f8d629117135c26c888b006e016425988ff13864b1c0bc95e9028e358e73f80731a3d270e26c803700b2270c05180610382347e8068ea09387136401b916300b2270c332822f01be05147508e7700de403247fc059006e08c40be869f00465014752488b806e458c115881311160cc434f92ed20563a944d084b311fe037c0bd4ae98d7200dc62849c3878e176404b96eb019e051405e49b38d7208ac01b8ef515d236044e189b31b1a347c77b84b10a724ad47814d1f8ffa3c1a4e1cef50b8e1754298855d2afe1fcc4e18efa95d300dc26b84d91dfe3a8c73d49c38d5e270c0818e7a93871a0c11580371d463bfc26b89c3271526ce35c8ef515d226cc77b8d1f0fde3c1a68fcef5045600dc40c8817076a204c1e182071e060cfc4d08231003e013c02a867b1c7e12cc73d88930d7e3c02574c037076a171c40983c30baa1a7c35195b71dfe3c0c2ae84d71b1a363c3c28d62936708ac01b83b510260f0c103858f2afe26cc35186992b6e3c0c25789a09367163c40c88170b9e17544d985831e0a159c5748d85168b1b6c33d49b3968a15a44d98edf0d7a3d147734b458b1e55fc40c88170b9e17545a285851e8a3b9c68f891b1df624a44c691769a3f206440b86c10cf62b9c3ed85391e052d165748d850cf61b0425749b3902e20542b085691dbe3d147738075260a4aa44948347131a1f5c8bb86c11df526ae375934a8e9749e480640098ace00243a549a5a5ba206440b8ae30cf61b248a68f66934336246c187851ac123fe02783312bd205f246acf930f4a173c1de83c30baa3c742c683770ae60d546b848d39ece3e1c03a89b29117016488b42598dbe19ea115c47d045609644e7888b11a6122c2428fae91a7395c23f8e4e911708ac23e8259139e394c5a28faa84b311f412c914b0d7300dc2ec85c70d71096601b85d90b8e096435cc4f71d4613d212cc2590d7208ac99c888b1ca63f3c2508fd29117222c72b84871cb5222e245848f1fe1096635c822b006e171c2ea888b11fa4c4c12c488b876a171c1e185d50f3a15643ff833e8d731ae411588899c0e397a35cc22b0a9b4ba447f8e56845708ac03b82618b9e1764283423b9fae3edc23f8ff4845711f401b907a819b03341158fd308fe3fc2115c49309023f3a066cfab1f5e121c7d9408f806e0f1c1da822b04621a7c15c400f934226944358895001e033201bc54d011e00dc130823b1ca63f5c2518fce8a9b15340478fce8b173e4c7c38f9f29363baa2b8ccbf196e1c2c632454d811e00dc1308fd71cf2023c11d8e5281231794194408f8476023c2a68e4f1cae00dc130823b011e397c34180910d5e40540818987130a38e492992dd11a615c434f8e628ae31abc40c88132856234c0008e631eee0ac42b8454d806e20642ec88170b9e10fc35292ff0a09024601b82610476023c2c58e5e811f00dc130854d1ba600dc130854d011e)))) (q (q (ReplayFast.packedGroup 6 0x19d22ddc145096112e653784ad8162234c2dd8a5b097216d42c784f9095a298a25cc5bb14b610fc4b688b5241e39f425c8d228b7702c42dd896d0da322d49078e7d09ba348a2ddc8d314aa17cc2da86390b1e183c30686110c1616ec47f8027003e10fc35cc4b10d7212ba2ddc443158a3b2c568456d8b7618e226ac0c5263502c6469893114aa10fc22191c7236a02c448a91bd095e1f848e2856726862e22058c8d3087e46d47d68faf238e24c452a85f3036a06a440d880f12aa18e44b5896d2416481c45a920f13fa39f485b8d23017e1c0426786d10c12488c313862112b618a42b6892f09aa02c437a8901157e2ddc4918e37242e511a2b6c5210ada2b047b98b8492b72d945bd84d50a6a24ba368c5af0da12556221860b0c2218343078955158a2b442d48eca92ab23fc4d585a9171e21340fe4953887e529a498c43f238e3ebc7d6886a922f191c8e348d394aa26ac46989158b6229ba47fc4410c5223fa469c9ab0b1e17cc469874b12da16a43ad48ff822a141a469c8d3087e22d490787aa91a725b446989ab0b1e17cc52d8a6f0c6e18443078a2314fa23ee3a194328eb71d6c31b48d38b16296a445c4010851162e2fb858a90d7190432292228f5739f469180bf0e02133c52d475b8c1e183430584410d1a2e3a3a5c3e1116a483ca8a8e7c8da322d4907924913f91ae637780a28d4b279c28a8abe8d47136426b8e708d1b1d0c2824675887e110c2fa86750aae19fe3be815d297519d621f84431a29167640a861d2445162e220843f291213dc380851d817e39c227cc5390a7652ea256c441087e110c2fe85552b2213dc3be8701017e57921c7c43f0942123c8da43658d160e3a1b1c36506c512a634780491a9a245a229c07b27651146034803b1cd1113614f804109b608549688dbe866713649454331a4aa51742fc81f68457012422942018bf219d2083c7c70b05040e0c68f10811f0f849158d22811b0e349494021ae220084352843f102e081c85d40378d6204f46fa4021811a021404786b9004208ac01b8fab020612cc0838fdb1d464aec74a410780423eac081808f011a021425986b9045600dc26b8d80820702340108fab007a021404786b90456206440b82070d32040c7ed868909ae114448c8991020e0a4c9fa8fdf0d7e19ec5a48fed0ff212c2083c0211f56023c0818fdb09ae023401e822b0d12114448a89110d3210dc01b8819102e081c94d8f3b003e19ec36086c304023f947b58fe326160ccc7c5408d80420234b8887591fd9040e010875b1fd902360108e53011e00847d58fd7011a3f6c027822b006e040c74a81071ed613fc76480770a39041eb888037008d040e341895b17ea040c7ef81071d9102360108fab0d06023c35c822b006e3a8c0468e950526010c26c8a391232494c44a89871b7e3b24081810728363f7a081cc03020509662269253130e4e2a100c6a90d7e1b043618fdf1fca3dac379876b040221aa117d37d247a4b32047c0211f9d023640c8813131d011e2ec85cf2791008635c822b006e00840468eef22c6011c7db86af1372023c74886d1130a4b7409889311d8904c6037942a811f02fc023803700420234777916300b208ac047833102620a4c15294431f7504c67e083c7076a3edc35789b9169e261496e8fcb02625c446a28757057104c67db84af09661f8c2d785a91f86234c4b3807b1e264cb443681df258d0236010808d1f765c443ab8fca811b057401086b9045600dc40c8817102620541038701008e3edc357867f0da226140468ae31b1236043858d450ec208bc4d292ff1f8604c47b3422f845600dc2e388130baa1a8c113855d13423f02046c021008e3edc33f86af04561b444c2891102ba00dc40b8815095e12cc04686610d4608bc7e182591ece45c42d4927c84b33f047db867f0da2262c47d815d069e54a42c58347063a0e0a117c021008e3edc33f86af04561b444c286b9006e17642e78813102a04c4b8893c91ecd023602384b3009e12bc0108fb70cfe1abc11586d1130a4b7438086b9006e0ed44098815078608c40468fc312ce3c4cb8881311ece1b1c8b5969d0ecd04c696e8911087208048b8891b0f561ec44358d9d0e063642046c047095e1c043f18766808f08ac01b82070d321bac40c881715c619ec35f971080431ae411580371032205c103808d02621a6401084d715be3602010c1310d3202343448021008e05741158037040e08bc12c85312afe114c48a891f25ba22449f78e57009e12b41bd87e71e32259c7ff4259902e204c3d187f30fb60c3c7f88fff0a760022117c15d1032205c2e385d50aba3ff4574853f15ce0962098c08d0042011c0ae86b9045600dc2e385d502621a8c2ae822f0d5e12a4a4d8ffc8953255491e94a0845f3fd480f84d70a7e3632098c08d0d121c040108047045604c435786d12286261c29d853f24a61d9c4aa8ff10fde3ff2098c08d0d12008402386b9045600dc40b82071fea135c6c08ae508a212cc48c804f132208bc14993f52176406a046c021045602347fc89b51fea1abc8a1853b0a7e3fc47fe87ef20050236010815d045600dc40c8817040e0234abf81310d4612a427c853b1b062b9c5a244f99032205c80386d90dd62b8c33d44a9806e17642e785c70baa1abc15e82cd20163a8c74d413180420574046957f0456) (q (ReplayFast.packedGroup 6 0x21b437795a695bf21747dc81eb07ea181c07881c90062007c2a78a8b02f927ee018801f13f6022c2a7950502f927ee4fd8afd05de2c4219ac85d1f720fd430381eb01e20724018801f066a018c0be4ac1887e12c2545c79710b23ee2531c0df245d28e6223961693d71c847ea49c58e3e3f52413c3f30e42209a4e1c3f3270d1ade30186b692930eb4a624545abe625242a249b9888210fc30280e109ed26d607092a29367111c88249a790ba1c84a2549a5a466511a4d0c74505d126763909032931f21742db498b8c0a03840e440f1803e00b40ba885d01e21c84a2e498187ea072244fc389113d258e1f1896284ef1fcc13b4979902606b4303922292cf48a40dd496386020e2419f495b881e0dca4aac39904320d02498d24f0b6924562058bdc8887110c91183b3105206b450e8675816229d223ec0990b5611f2221c443087e3f2c01083b5078600c400f89150a6214fc33a8f0702fa0cf40108f5f1fda10fc7e587ff20324092491c4012de9245622189150b5e29547f6843f1f9611fc801491580420ed41e18675164e0cf41cc8ae68ceb00847af8031003e0c3c18f817d1e0d110e21f8fcb0886155433a901291ef110422190392076177246ec96d1143483c7e8486b8a2a18e235dc397086909b64d5826c8d6f110421f945484db09b435d861b019a1d64324426d81161ada118c26d04611fe60588aa68f5706b42fd859c8d7710fc257808b14a91ade2fc85fb08fb2d5c0588a9485ef1e8c40542f595a203f4590426988224b9a082c99d11420412045c2f708fa09a404582f512b61ada17bc2f504d211f4013801f0902124c17b80a8811710fc04546b7887e1adc8dc849f23691ade2468487237d1a3e30c864885eb10fc13487f90f561adc13382f5231a09bc435826d0d761a3c8e742f5887e1eac3fc82690d6e09bc435826d0d76099c23f8049232e01d404580030fda47bc17a91ec90d7467c23f91a885eb0bd404947ab84d210fc8db87f90f56464413388dc8f5710fc8db88f722b209a48e9886b028e1eac26c909a91ef10fc8db87f904d209b446ed1dd092a474a435c01f08fa009c05282688ff309a423e8027003e02a235dc43f243e02aa35bc6b7237a120c8f546b7891211fc8e4464587c65612134c2690c891a8e0588a988ceb14e45314645887e191482d906308fe41a2322c43f0c8a122c24b91b68c8b10fc8de848523a512ae20784352bea0f8c5518fd1151512a63088405225512662fb9488819b186c98440b18162010c04cc4990882110c04c84b90c8e18fc321847f1fd23fb42ee4099887e033404c84a8819b10fc06644a9887e21ac0454499888210fc221838f0116191432080cd013217721c7c43f0c8e18fc3218fcb1f8e488a17ac979221d010e21f891500860bd405882f70926127c37691b885ef09a421f91b509324754137826d234602ac21f91b5093247542c7808b0fda000c8eb91d906361dac25442f5816209a421f858f0116121c240848d237e09bc133919d231601d43f68003238647143b5809306a623744b188f684d30e3c21f893080872454058826905ee125c351847f092a248c4aa849508fe11f40138675274a04a40a284ab04da097c86a909d23ce464c05786b70086478c17a82a50eae478217ac2f50d761f8c8f244ab88fe125423e8675028a04a401393a512ce012434884ab04ce2602255c47f092a259c25591950ff2464a4b3d38f22b512ae23e8675028a04a401393a5092a11fc02486910956259c1378981a1aa4274057829f22fe42a24b3d1a50ff2469a255c47d0cea051401393a506fe09cc3fc90d70956427a491c26901620bdc24a847f0d46125c48a847d004e007c21f906323ba09b4133921f232202943d5c147028a426c25590d285ef09a417b8a6e8da31274aad42f7887e16d44b688b5241e1b443d54269816211f421f8923237a46d48e382690cea0bda134c43f1246471c8da91bd016211f40138269274a0bda134c43f1246471c8da91bd016209a417bd05909221fe48df4269887e248c8e3814505ee10fc4919095122a47041528a6f0b6a25b451782b729fe09a451f88f12339248e058847d087e248c4c091b90946415c33a843f12ce46ea4c0c43f124646dc3fc91ba92472454058847d004e10fc24584891246417c8e88675274a099c0a29099231e434435e89c4924702c4244848b08fa10fc491905d0cea259e0da88ff1b31248e05889150ff2248a4adc675028a5532491c489091610fc045905b239209bc1368267233e487c8c6868f80ea11f4013801f087e1fb400191cb239a1a3c04988d924f602948548147212d2456058847d004e007c05480b1087e248c48a89319262415c24390589263124c2409060922b10fc498906920b241b48308483122924c6498847f092a418c4aad0670ff24192498c43f20be416c82b84890ff24172491c0b1087e29bc491896d071e16d424b848b094646ec8db87f923710e3e24d838e924710fc45a920f0f5602c421f874b0da20e3c8e391b5092246f448ac7f928cd24069868f9491a71354a974675804e007c05244f98406081447144ad87c6269a058c4ad14de234c05884b98c8e18fc32190012006488a058c8d3120219d425c84f90161240625c80b111a6240427cc4f914c5240632291f08ceb3fc47f7861b244512e652a84b90b56) (ReplayFast.packedGroup 6 0xe3c013877d01de27049038305288e169455d40ef87aa09b440e95070e02135c2f58499169216ac5b040b1808629bc31f826c805b29d40218a6f000e09b431f8978804f110c47b4007800e010c53784990e461adc013843f088217dc27b95dd0e0200342ce82f5017e1cbc016858b170217b46c6402d88fa09b2013c027000e010c53784990e4610fc22085f709ee5774380800d0b3a0bd435b826d0e5e2a3c5518aa714fe33ac2008617106a274c90788210bd611f454e4027808629bc00385f709321c8c21f844109ee07c4aee400781ea001c3518b70800f0a4407a80f1008629bc13686730cca007c21f802d0c8618fc0f880ef004e1cb400392230162032406289f0816310fc0588ea509ae3a42148c0f501e2010c537826d003e00b4321863f03e203bc4f18027154619cc332843f0e5a2a1c003870b018e3a9491140f181e20a4454c85f301ea2dc2148c0f10bde17c407a8aa281e3293c14880f085eb010c0f38a6e85231d0c17a8290804f009c0e29223076a0f1c01082b281eb010c537826d0c7e190c013801f005a204c9d7922301ea071217ac04314de079c136872f01320e3c17a85a512a62bc4200830513a622d418684d914b50c36b788a1c860b511c41a861315890bd65ad8b49152a2aec26c83d3288e561c0de429181e2277c0218a6f04da296c28985b114a903c60218a6f097209b2058c26d1d2e3a64321863f2445010e35c82f514fa183c021872f0e8e02c407881e115c61a92058c74710c6226417a8a7d0c1e010c397866d13ce032c31c8291081625ac903860f060a2c740f080b115110a460f08413035e226417a862d0ce600c433b802d10260fa44fd87550e42569414883cb061a12aa4fdc3e91656226431695a50fea1d9a4d5c58f011626ac52a489985ea29f4021872f11322b8c4fd8a0103be5c4c065840d156d28060f589fb8e5e29f417a804311322b8c50080cb081a07944fd48999132280444c80430cda0bd453e872f0196103420581e515612806021866d05ea29f43078a8d0c7127ce08981b6913303c435cca4f05ea29f4021872f1132296a352cbcb060b511c182883485eb1a9447f804314b60bd42888a5485eb288c53e80430e5e103417a8c0317b91a963978a7d0d4a010c500874713e6102c2f18bdd15be009c00f843f0b1e1ae2352c0430a2a1d1c58a86a505e22cda352c515008629f43a38b150e5e183c205883513ae231c98a86a503c21cbc53e860f0a2a010c3a38b15081620d44eb88c713a622d456f801f087e00b433680ef153202c4a428a1117ba4c5458083e910ba163c3528721056e209c2588413256a10d256fd7090a2a145c5a44acb87365692508ca110a2a2dc2556c6070f2a05f40e44a7d90da29f2546c72f12d6481c587489f87c6227a50bc2a1211922662f197128ff31e94b374675880e032a255c027003e10fc0518b4509662952021c043099a110421f84ab164e5b9c3ab91c723b647cc68b86af0d064af4859898500022262255c6b70cea21b43fc860f00861cbc220843f154617940658639073e1004203896d151e2a3490788210e02564454e8863072212aa2e8c683009242ca021c441087e1adc02184f52dce133c2e89075142e21b4553872f11fe47f453f80f926f5285e2e880bf0bbe21b439788ff1b19174643687f90bbe1cbc2e88adf0a2e02c454a89ab0e8e163c48a8a888ba31cbc50887470a2e2c745ab840b17ba0bd62c789aa80872c1c02187550e461c0435b886d0e5e10fc5a089b9155a2e6450b85e50a2e2d6c25787470b1e0bd42e84aad9b1e275c4638aad1596284498a874716392ab66c789d7118e274c90785e510420f7c55689f1262a1d1c5794d8f8c1e1cbca23883508162ac63a38ab096832a9c5518a8714fe17941ef8b0bad22511a583c8ff0d6e1c0439180431b1e07845858d91160e28441798b409b2317946c8882096171adc38087230086363c0f0886d1382481c6cc8b0b16860bb4a718b209b331cbc3078b0f906a10042058747161d36461ea83df15f1363e436872f154e2a8c543860f0bca0f7c3a388211512270420593c080871d5439186b70c5a363c021886d0e5e2e646c88b069b2b044c9434d918c1e179c21f8d9116ae12bc2c7948117ba284420081e51681364628b88ff1421363e2f387550eae1adc436872f087e363c5cc8acb081a2f742c78d9526962d5a6c7c62d008536360da89fb0ff2511c05889d3160e22d4a414d81828607126bac16f03ed358e07c8e369a9b008415a4d1f881a2f7268bc43f238e476c24191f29a2b5194a314c038bc6296a5fac3ef28192e3e1ee82a503791fe63fc8b9895a3183c3088ad0971300841e383b505692afe220843f0c0a03ac27b49e78cda183c0658639073e10344b689e714fe483455f46bb87c61aea5c2c1ad29552dee18c917896ef210ca654a6387e2298a5a2c43f168a519c2418b65892241625a7c84312192d1621f91b50da24752593c441087e1d54b734b11884a07da4d0c41f13412bf6415842895d3108417549fb93f629fa573c96b241644f2572c71f28b92b8e2f285e316e12b7e05889e29583499431a49fb81622b2a322c3890c8921b6220868d8c4e1a32336c5e70bc62a6219ad4d9086903c642e8fb928ba1c841fa860703d603c40e489270cda009c19a9241086a103c4fd8adf1582))) (q (ReplayFast.packedGroup 6 0x88c7c2409384a240fc0998e731f4e01c4809809300423d7c1048f8506a62664594831909363c1c8978fca84a3001c7d380211ebe206440b83b507861b0437187db000619ec81d833d06362c92038c0710fce40fa038c007012601c47d380211ebe04cc739803b10320f0c2ea87f32076443c465891126163e1410486c3069a2472049cfed000e024c10481331f4e00847af8819078e205c1da83c304a24094361867b0d2a1a5c349970520761edc81882b506360a846d4425180423d7c09991811ce5024e1a38fa700423d7c0998e7300760ef41e18f8504ce0dd2038cfa700423d7c0998e73007601c41a3809304a23e14133cfed22e2236446f927b111e443c370903b20261f6c3d595e12049094603880211ebe04cc739803b1032205c2e783bd00fe091c0408251049a3b6c0ee8fed1522099c81284910d5e355443c8d1884cf3e9c0108f5f02660ed41e186950d2e5c1481d87b706363582049c3bd07860dd4040837680e33e9c0998e731032205c2e785d500e202047f68f29012640fc2c683550ae635c4702824b0f6e124454886972049024e7f68e7300423d7c40c88170d922a443719181204901c67f68f851f4e04cc73986bd0126237c0388f2900fa25d476d40939f0a1af4049903f1f4e00847af81331ce600ec40b8815111e1b8480987dd2076443c46589111fb201c4794807d0afa3b6c3eb82d50d8a40d2049cf8500c23e9c0108f5f026639cc01d83530126236446f927b1252443c81d8fed255239cc8b787b72732404a099cfa7078e173c1de83c30baa04cc03b807b00f23b6c1718f851fda3ca41b982c906a21a9481f858d0ae63742099c0211f4e0ed41de83c302660b7c2af836d0fce1fcc1ba833d04ce31222afc0211ebe0c6c3f9903a86db0b7c09980211f4e0ed42e383c30baa1fcc81d833d06da4ecc4cf8f071f9615742af436d800e1f9c81f881907861754133834d13da3e1216fc007026600847af8fa7102e0ed440a83c3204a0db47f687ab0d721f7480c833d20063f2c24482df00a22c947c295790ece1f5cb3592a48f5700847af831b0fba40ea3adc48920051ae6003902502660db47f680211ebe0ed41e187dd20320cf48018fcb0912014459287671eae4a921b6d025026600847af8fa7077a0f0c81f880326e63f2c1b683770d7240647f646b980423d7c18783191e0e01342a7932886db4dcc7e586ad00423d7c1e38817076a204c1b68f07009a153c35c830f0f4605f434d815320620ad479482a106aa318235cc0211ebe0124342937f042d0db60108f5f0d0a4dfc967413386da3e140038209202600847af8fa7076a0ef421a8819078e205c2e785d51fda1adc09986b90b061b247a283710cf6099c405869b0d42409481882b51f960a8480c8daf070236c235cd0131fda1adc099805d207e159ca748d8482673fb480985cf0baa04cc79446b7800e082440c8817091a12048128fcb0d861a5c33d436da0263e9c1b68f291fda1adc16b436da0260db446f89291fda453435bc48720051a960108d511b9e000c99044f18d8a205c40a87d70ac211e4246800320490db67f686bd22e23f642788347057e0db476d46a3809a4b5a16fc0211ebe1a1440b88151fda01d481690350d8a08f416f83472cd23ca233bc3bd07861e941ba92da89db0ffc1e985e71d3a06f2236c1c90aae156402b86a109da11b2339c2871d56105c1e58f69001a01f43808443056919b61df83b10675199600380d32d7d033e06781768933314c9378c56889f5bf46584443800e113c0e2401b80364d3a013cc911a7a324a00fc2ff1ac9001e003802714dd001e4d58499149e29f400f89df000e0bcc517400785e219b42218665146e28a4003964f080225b44bb920f110a29d452385e507aa541c41084290efa1c041c08e83147d110e2218a1c8cdb110c00389eb2ca22a0a332cf1b157e2b8a2c5c5e71e3620ac2ce44438c5a126400f92b081174adc4b6403182261074930401f8116009c537803111fe12640fb801f0c020fd40038509028607242a79502806323fc00f84990c5a00c40fb88150c4e2e12018c0310b1e022a018cad10c5a12640fb8443137203e408b8ae30b1618da00fc02714de21b400f96a5088623fc01889ab01f2045c568875b0b1725ac905858b144500c6003970c803f007c013849911fe07da00fc031003e0fd4303950502fa07240a184428c870e3497540ef883a4c7a045c08b01de295231fd475059e2f722ddc61d1071169637587608b3b0f4c445458b9c6e073c2048b2089b32164486430d881e0c3225cc411247112ae06f82b28933218c0038a2908fb1bb43b24443800e1422220c60f10d510fe4239112871f216474f430d871243c2182c39b28250bd643182918dd62022136c3e92c3903d60d58811081a568a078c6eb0ec903be0038509087e16ea066c0211e8e3cd429c8f58816321fc410409980420a840554043878e3532016c4890946415a013c0cd000f010c537800703de010c53780070f56009c5a185fb035a02c49118021078e0ed4016872f01de1d5c04c82b509322adc57c8b37288e48cca1840ef804e010c53780070bf606b4058922304da10fc7e58fed200611fc2d88b34804f010c537800703c6009a04cc04314de078c003402794fa100401680b1008629bc00385fb04da1cbc04c84b90c8e) (q (ReplayFast.packedGroup 6 0x1340e4408980421a143408f5880cf019c25184a51fe101d66bf823a806f15344444035806a17642e78345006e00d4028847a80e73dbc24f8f70806b00dc03a8071004201cc049809901563d3c7a98e451e7a04f40348089006a08fa04cc0990a9a1b544c3898524f64b744b28001007650ac72940999fea405c72f8fd7027a1a2c245845081271d5cb884073804201cc46b8757012602ac7228f3d1d0e224c7aa4093853e3a8474c8e391de23a52039c02100e6024c09e80991ea6405c8a78fda8133024c09e806d00ae00841508f4f1e7a01a411f4093804239141508e6280e702647fc406d804201b40398f5280db0a8414f8ea4807b00841e383b50566235c021403780ea008401b8f4f1fea3edc348803d052601b472f8497027a11447eb406d878e0ed401082b305263d3c348804902b63dd496c88cb1fae11fc7a6403d80ea00dc7db8ff500e208f403a80371f6e00847a78ff5012601c440c85c7102617543fe9007007a1cb426685991fba246449f87f1203e155429c88631c160bcc28c403d80ea401c0108f4f0d220124719880d0b8e204c40a85d50d361c6ca4e901f26fa14e448f89891b0638747118e2510fa0a5414e9431042e270418a8d65080e0e4c7014037812601c40108819102600dc0558faf00921d5c7fd86ab00da09642e884cd0e5a1a6c7fe822f007901b601080ab1f5e0124149896524f6261c6bf941c807b1ff47f84037812601c401b803d0eae1254066806d0096051c05380a51efa01dc27f8ed6819b094435584950d0600842e385d50fe21ff406685551b0649e4131874d1e59094635584951032204c19985d113a213344c3927b1a8e0a4c396869b04a215449694251809217642e785c70baa3ab411787fd1d3501b60108f5506663aa201ec071012600dc24a803d00da1d5c733406d80423914024881910261aaca0e85d1130e133493d8d4705261cb434d8e6b045e1ff472d403d80e2024c01b8495004217642e785c70baa00f409e806d0eae3d5493f854680db01c409e914f092a1d5c7458fde806f008479a868504a20a7c74882671ece01b472784a3007600da036cf6700423cd4342804b04b201b48588ec484cf008479a8251053e3a441338e4f0096051c053426780423cd409e914f1f5509460108f3504a2393c251803b21122592128c3c7076a008412882b31e6a1a143ab8fbd02b63d9c8168faa82b7001c02583c30baa0824131845300f6029c1bd815b27ed09461288e4f04b20f1c1de8d450eae098c7de8f6705ca0b2c6d0425180423cd4251803b12ca1d5c93d8fbd130e1aac4e8409380ea01c4010809304a21fc435342519f6e094412cc7fd1a4d09460038fb700423cd47dd82a10d163ebc2e385d909ea0f1c1da82b51032205c6db8afb1a8a136c3b0867b124a3a4497f93591ece01b476240938b8e176427a807500e20084049868904ce1a9c128826f04b202ac04c804926fe259212cc26f004212541118f5904b21ff47a3426f80420f1c1da82b51e9e3fd415084d71b6e11fc7eb4251800e171c2ec84f500420f1c1da82b51032205c354867b04a23d3c7fa82a109ae2bfa128c2090d5a1ac41288f6f09ae2d1a133c7f100e1094624a8d270fd63ffa11ec4931bad088e34480490542255a049cff9202e12543f88007202e008440c88170d4e40ac04986a90d6219ec1048f78812700847a98049045e1ff480540758ff601c2039c2a51d0d01c603a90251fda01c42e785d500e61fa43ff80930b06404c111848f090239cc7e5826f00a20dea111cf29207e0ef41e1848f0d6e39cc7c2837d04de0d646b8407380ea40947f6807100e6024e3f487ff207e159c809407380ea40947f680710446024c81a86b500e624ac14b823d1d023e1211ec5cf0baa3d0c2c687eb0b0901ce48d84791f0a01cc7a18f288127001c03a90251fda01c440c88170d7e024c57086e30cf5024e01080931ebd088e03a90251fda01c40108f5f1b0a024e132826f1f0a39cc48d803b12562244111899280eb3fb40108f5f0d0a024c809848d00ea40fc099c567210901d603a90351fda024c8098071091a1abc0108f5f0d0a1f7c369903b130e261493d92dd05f2063490b8f071e523b6c0a9836b00fa0a8c0d18f850ac20d3c6e18e7280eb3fb40499013091a1abc0388817102a01d47c286c702660da41a787df0fae39cc81d85611b864e0c4be4133800e205c40c8fed0126404c03a8f8525fe1b1c104848d0d9a01c41bf85cf1026175481f85830ace389c400879b0efa579c3508dfb1c423f2c29b853b24760bf470283931b0901d624680211ebe1a1403a8133207e368c9c1939e826701d40108f5f091a1abc34288db047a26141a392dd09e1024e03887eb1fda04cc0498e72844704f48014133a07e01c41e383bd04a201e4099826306ce02b41bd92f71b2a4d42099cfed1f0a01e40388267044604cc7e5422380f200847af868526e640ec80482a3130e054c93d82231e0d099e3ad8fec84a340fc7f685cf0baa3ca42c6857304a23e143ad896884a33fb4038826300f63614054848300a23f2a111c0211ebe0be43fb903a8267400c0108f5f06664e947584093804246047af407180423d7c0389025026639cc8c08fec80e301c41288805000e094481f81331ce601c480980211ebe00ec40c88170d2a024c33d86c31fda) (ReplayFast.packedGroup 6 0x1162a680088087010c02397108087000403887ef0fc600d400486cd00420f1c2ec85cf077a171c2ea824304f6010c1748647028a076c9d280a5129e01440fa855d03a65972021c24123060982020c62f06ee094a000c007008201240398067041200243668035004220642ec88170b9e171c2ea80010a8e1abc0218045061e014c364867b12e619f4034933b00b6261496e818d08f23c2c030806f285a0dc40a98ebd27f249a2029c5d50bb200842e785c70a8e010c40b8813100e1a843d185310202166a022c067008200042ea85d90042173c2e38547008600d4004804900e61b341da83c3008a1e942c18dfb2abe201a022c00700ce010400085d50bb200842e785c70a8e010c00480730412206440b8f5b0d9219ec33e9084808700842b085670ad23d6c02e8f0a8003001c01a800900ce012403982090042206440b83b50b9e20541e185d50d0a0004350912f0cf60cec35486c90da6160c4c3927b008635846fe8dfb042e09240228df30f623c12021c00700121a1401a806700e6205c40c820900920004350867b225e1b24020802302663e2c18c8ef28047008c7d14001800e002401a8067009208243668819102e000434e867b0d92201a000c03500121a14033804100e61b340218f971fb640ac357933b0636261c4c2927b25ba201c10b818d00023c7c23c856100b9010e01083c3076a00d419e80090d0a019c020804900e6010c04c80690d5e4cec02d8987130a263493d92dd111e08540c680531d1a3c440a9942880a7001c104831b0dc23ab47928e6b0102054c01980cf0149010e01083c3076a00d419e80730542010c6d44041809201cc0048035004217642e785c70baa3d1c7c786851fa64cec4c3927b259e3bdc897900f019a443c10980411d36235c029404980e6002401a80491f6600847a38685102e204c7e9901926760c3c066898724a649ec1158d470a621e8c34d80538542402a024c07300ce002401a807100a61a140248f871f561abc99d8987130a263493d92dd111e4b3c0c686e11dde3c4c727804d010202948af81471d2101260248f8b0d5e1a14591933b057a392c4c389851dd604f496e810280931a1493b80a7016e2c8c7f1813100921a1440b881324a649ec1158d47042e14c418787a30d360a847ed40b78d0a205c2e788130baa394c735901926760c3c4c3925324f608ac7ee8d470a621e8c34d87d91cc6160c737870b0ace389a053d2770d0a029c7f180b70263261c6d187d91fc902de93b8fe30092205c409925324f608ac7ee8d47042e14c42668293061e1e8c34d85711fb5029e75b92770d0a205c40986af20324cec1878987130a494c96e822b031a14c405b81311e061f643d1869b014d04c609e8f18816f1a1499d898724f6351c14992531fba13344c292dd059a04c405b8e7f1cf604f60a9804d0a3502de9ac8eb51d0a3aca029c007041200842ec85cf0b8e175479a85470d061abc0559015059a0af44c28e871dc64b74029818d02623c2c75e80b72425029e77f8f050d5a088a039c9ad0011019e004807300ce00d400486cd00424e54039c03500420024366827300e601e405480511a4e313a039c14b006a008400486cd04e601c41da83bd102620541e1837310c201cc6b78d891b1604f46c38d770f4a1f645eb83d5067a27646b08089910a594a039c0710296218401a83bd07860dcc01080090d9a09cc03883b5102620546938073007a1ac40ad87a50fb20cf404486cf130a24440ff8211014e35ac6b48d5f1ace101c2f296f5093e0ca2108c0211e620d4478541ff9a8235b4176823882b7349c3668021076a173c1e185d50b0e201c897833b02b60e146ae8d731ae216547a38f8f06323bda0add011093e3ffa0a5c86300e104f640a8d8b077a0f0c1b98d6f0b9e17542c3832b1b09029e066849f014d03367c7831b201d02667f1831b1f15002604c8008814f3e3418d8ffc813301c43ac971080d300840348f311eb20c747714069a5ca0c6c18f8eea807738a46808dfd2c7a3892011c0211eb60c647824009806a01c401083b507860024011827300f600ec034833b274a00847a783c7076a3a84159829f18bd01a601d80090042008c139807b2c66001c02680211e9e07fc1e385d9014a05140a38ed1017a3a847fa844d015e00cc020829f202e052c0a982111e3a232c467806b112a21a46df8437099a4bc47db403b80120084011827300f63d3c7c9831901323bec7db8075009a00847a780a5028e3a841998ff4804700240108f4f1f2600ec7db8069014e358418d8319203e3bec026864b1e3a02a403d80231ee9029e01d8fb700d2002401083b507860cf419d804d015201ec066403b80423e4c1da83c3013255c401d409980423d3c18d8319203e44bc77d4069888a01d2004c0211e9e3e4c1da83c31cbe09ec004833d203e0c6c6b08c01007700847a7803d1a7e0a8414f8098801300847a78e5f007609ec7c98fd7014e01a457080cd00123edc348854b245a3bec750813d20463a1446a413d800e00847a7803b1032205c364867b0d360d9480b40cd9f263dd433b87d92045029e72f8fd7091e1fbc8034009800e08240108f4f1f26206440b83b510260f0c89786a106763bec33d87a306321b243f78531204600248034023809a008c0be8fd70a9e401c24082d681333a8446b90168127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b452f406590ae0bfa031c5cb0ab1008e2748a3b004600bc00e84e902ee0eec031923100d23e9c3f696331449018e0ac8a4b07f628641ec81a905fa008c017801d09d205dc031823714f220441a9841d146601940c095ef121223cc1ad8d6480cb28cc1038421144a0c7c0329320863f20441ec81a905fa081c1ac90ff0752451c0b389c1063e297c85b91b10f2a29c21acc7b106b2299487181672c72297a210c209040e43d48928167063e297c8c287d90fde461cb4187b114c90d4e5258a1907b20bf4012802f033a287ca5289d51212242c5329207116a3dccaf987a514be168c29181f70c82161a11bc421109607da031c15914960fec50c83d903520bf4011802f003a13a40bb8209004a08dc53c8421083e067450f8a3306a6297c0318a71101e108c5328187227a230447182c1223d108e311962886a708240b3969521ea438c53283590f8643fa11bc1591496286417e8023041208dc519841d143e0d4c538806314be0c943be93e103ed0d4e30b83fb07b258dc2139623231108de4178159057e108c0ea8a19004600bc00e84e902ee08dc5388a19004600bc00e84e902ee018c52f81672201056650c83d905fa008c017801d09d205dc104802502b20fe42098411082a06745198a79085a0d4c11b8a7102de297c0b390f5144a5b4c0a282c9214d0d4e50f8617146608244ed965901ea4bec07e88c7218a42ac4eb82d106b220da11bc81107b206a417e8209040e44048c4914922420c7c1ac9625216d05661dd923110c63e9a011c02f003a13a40bb83bb004a081c0ac819d09ae104c91884f114760c64034823706a6008c3ec8f5e89e300bc00e81771476082477383531e0a01a43ec8f0689af28ec1c08a4a82b313a40ac8a3b005e00740bb8209040e289426b90e121be0d4c18d90e709e2439226bca250412081c1a8835521d243ec18d84f121f108de104820b041a081c1c0831914963cb420983ca82b313a4104820702b20d441aa8a3b063a0c6411b913482b313a4104820702b2443418c8a3a82b3081c26b831d0632289488c815909e31f6cb1944d789d228ea1ddc01d005e06b4274817709ae28ec0178025035e0eec0ce8209040e13c47b08f2f1e1e3ba41ac831f1f423e743ec8fa489e3082410384f106323c241a88f2a89e33b941a88edc89af290c1ddc3bb035e0824012802f041a135a274c01d005e0834103833d06761e740bc44d786e6126eb40837489270eb41b9448387025a22240c70f090220fc2e085cd24aa0ec437f4481875a0ee492a85c50dfd0c563e8831488fb0e04b3f447ba0864104823813720ed11e603e91fc836706c40d980331b02524a05bc2e9016e0b8a22cc3e32b81114e17495c5026511461398ad2889b188499f442797e207321e1c25f2a510e1640785eb12050dee0e5952086e3165428b85b486db1cbc065436baa1e14240c0872f29cd0a7614e883c86d3183413343678a5606442c343658bce3c6a1a7c61125f50d3630785e110fe3f421a2c7c30f160b5c18a4335850e035408e9444820b041439a433387a6259c2ce432b916a483cb0643298ab23d742aa43158c4620e217fc5f9070d0be645a920f13fa488440f42df8bda059c2a242d78e9e1d2402242af86ce4bda156c2ad055e0f2a16ac62725810b3641485c10b9220f491880ce857b4a049a142a38cd20e34180866b0cc2026214ec6c524aa1be402342978f8a3d420a8c15106960bfc455818a826b1bd405a813509a21464476893a84df16c4375880084cf178431b426193fa229c73e425990c211f211ec617047908fe45989c1047d094622c80e709ed08fe73e8d23017e1c047f0423d881a482c9038e37106a03e43978ff684771484306857684731844a3986348463015c27984710d4220b2003c00722a108be00393ac8457001ca544223800e579a10bc0072b8d0856003966a8427001cb364211800e508a0ffc0072b990636003958082ff001c85d415b800e39620a9c0072a9d052e00387ce827b001ca3d4133800e4fe2098c0072179040e0038e3a8203001c45d40cf800e38f2066c0071ead02de0038dc08163001c602409b800e026a053c007280d026600390ea8103001c39d4075800e430a039c007292101c6003949680df001ca43406d800e2f82033c00724c5018600393f680bb001c9874053800e4bfa024c00709d1011e003817e808b001c33d4033800e00ca020c3e3066900d631187c31071003e00787888013013c11840018002011401a800900821b34010827321721532000c03500120104000858f0d9a01c401083c7076a0ef4409881507861f8c3f78375067a09cc17188630092011c76086470592356c6ac8d571a9e35446a985e507b62342023c02107860ed419e8047189501261e383bd05c600841e183b5067a163c40988151ec63cb47bf8ebf0636191c6af8d691ad6353c6b38401059e17945ee404780420d4c7ad90371db20c6c1648d4e808b010400486cd006a00841398c4e8087179430780b08083002436680350042011413d80430082095c36397108083002436680350042011413d80430bb2173c1de83c31cda0102022d71100f64e9401083c7076a01c440a80430eae0ad439780450002163c2e38813108201b46d08db71b7636f42f7840b17ba191c6dc40458012011403d86cd0bb2173c03a8051084d) (ReplayFast.packedGroup 6 0x40f481f83f924610d0e01b820d040e0d0c1d68547006e218429d43a9806e17cc30c83d3004a17d4291879d2b320cac2c3815d24d2242c19983a92bde2cca211c77d084514fe0ac8a19006e1f0c3f287df14e214ee2f9837f0c320f4c333801d005e3b4c13b847102f214ec2a58401066615142a6853f0a7a473a2a6cb5d12022c0a2a5cb7312022c222a3c84b05d50d661f583588a770834103864c82b305644258949109600dc30e801d005e083410384e90a7619242fa817906861f7c8ab453b89d20074017820d040e16b43fb8e6086770d0c3fb833a89e31fac3ee834088a3148416f4159806e05641bf84e907d6008c5124359841a081c19e867f0675056601b866f041200940178679041a05643eb838d09d20eb41f58373033e0d6458481e70a8d0d660178025033e00dc27483eb1432081c1ac8b05040e286401b835903ce0bcc506435988020f4c2f984f082b300dc50c815907d629c401b8a79080214ea0acc03702b228641e98a650a96079c1ac8a790852242490384508a97152c20083d3085224249038f6515ee0bcc4fa454b9612151e1798a128a770f4c10682070be615143e9833289e315149c6833282b308241c6815906f1135e442859c890b213c74944318c3a514a1b7c9092416481c29b427590c23b4a0d3c38101db0f54941881e8047082410384f106fe03b43be84850046077c0f6839907261fd413a8147034e29ac21884d706de14ea0d3c3f5034d14ee214890b241e2f345384023804603b43be84f107320e4c29d8795149628ec5218a1908fa297a29dc0ed0efa13c41bf8023149633ac1c98a71148614ec50c4545ab2a10a229dd5952bdd14de71b9593288d14be4598f9489af0ffc1fd8ab284ef167c13b449b8bca18da211c15d0a0503b601180ed14950fde104820b083a14ba076c4f1073200dc1c9837f0046009401780ed033a07dc535836f1476290c50f83fb2bde1844484890b084e483c0c38a6507ee297c7e8950314e10fde29185a3084659dc53c436f879e0f4457a40ed9456121407684f106de0f440ef8399006e0e4c1bf8209040e1bb442a8275028a1d9c3b2871f0e5e0fdc26b84290936242455292070a37183c41a44d78412082c1fc82e31af1126e7c88a5687ef0074012802f00562a7c7048f9116cd0dbe1048025005e081c421836f1d4e33f43f4814504e903b624281af03be008c278839907ee00dc535837f0412082c10682070dda09d407680a100020f2c1fc8a7107a210a4485920f0cce007481494310e02295c42084cf0bfa5052242c43313b511467b28a42886710c41798a2a8863008c525442f883e10b6104820b1bf10a563038980838b135c52141a7803a00bc5564023834e0eb420781c5085a0e5c217829503d6008a217c1c5072e10b40d383ad081e008c20881eb15aa2b4c17789e8885b069c2078a428577481c6b282c5106907160d38413143e07140d3841514f10a561cd8484838b069c15d81a7081e0a5452183f9147620440d581c4852b185c0d383f90412274c46081cf01f20fe441a842d05290aee2088a32852b0b3c16590c8838b0bf4b328a2a837f22c40df41b38b560e1a0d3c1c507362b4c0d382bb036600dc0e2839b072220344098815040e2b645768aef15d62b6c1ed85e505fa101c71a8f5f052a0a846b295b8857710cc0e2c1a7076a55220d9c1a7076a0e5caa441a7841608340d383e90796172400687010575069e0d981a704160094106842f038906ce0d381b308621bb4375849a8863082410384508367069c0d984308937007401280a88863082c012820d038b0f2c0d680ed038906ce21883e7034e14dc0768207054a285a076c01d0056051c07641a78a3614ec00e820b004a08341e58435038a126c0d980bf034e06b40d7801d004a0e6c1c8839715522a045768ad315ae2b6c56c83dd101e39f413f84092ca914ee21996d3144914de006851b246114be08982e2853f451414f90908a37289421784f18dda58ca24dc01d004a00ac0d680ed03890eee39583f313f1068e1c883ba82b30824012802f041a067cad881a280d308241068daa806f05644ed851b06fe056424d806907aa14dc27894a5143217ec0d684f103560074012802f0cf2242c30d853b0b5a169c2d887ff14be14bc5328a51014a148430a80372c860e1229dca190a7317ec1a9c61b06a514de034849b0a360f541bf820705e628ac512839309fe290a034c06914e1126e28d8a4b073628921ddc209004a00bc106840f09360eea28dc15909e514661c084ffa98257c2279c4851449124e90788b507b6124a278ca1f03c62862249c8f12bed1216104801d004a081c210d3912c650eee104820d12b50ea64258ae886b30ffc2008acc86a72184324431f8412083420c81990f960df217fc3930de2201a0acc1ed02b2218452f85f50b5a0e1a13bc5f50d1d08de2fa85ad0c9105660348a3b14e258f450c40698cce082400e8025005e08342fc885700ca163c2d685a70b6205f4a0a8069046e294451d8a650a4207b40f38a19033e287c0b382df2d2a05643be8a43015220a41c98492846f01942d8801d004a029403485ad0cce5054017817d147629440ac8167143228942d8801d004a029442b8209040e3ee43fb827682b3056411b9107092e440a11bc485091644120acd04d209611fc827406980ca)) (q (ReplayFast.packedGroup 6 0xce01180328b37148497145999932155e63082ed18e9127638094d288cf1baca0a42e7822a07f2015c6032c41008e5128023052600aa172d4631a2a47cc24e906c851f0384a20420da41608fa0fcc74329e506762f286331fa104960c095b2823b148c2cf8586817701642ad401d83f21d1c31080bb022e007205dc5230b460b9c05d939a804b148c2d18621020d007629185a3003a1f2c9a1401d83f21d1c3108025003a0ef41e382e4803b168c00e802f8bea0d4a00ec01d023a048c017812503e900be29185a30c4206b4300828f00ce3aec2ab84c90b06041c4b940258a46168c083936c803b04943a385230b4618840178025003a08340ce858483f31bb43a3824503f21f943b241f98e8e142437687470eca048c08e86ed2c6609143ec81f9051f1804033959883f321844318117024a07e2122c5230b464d0a092c7470a46168c20e8f21024a547c0cb81910b36008caea82e9291600cc12283bf051e088c2cc877b008a119c7a085548b33088c2d186210f7a143c2cc80448b373c8429185a30c4202ecaea459988ce344a2c0c7650df21d9a2bec8610d1d15ce42b92ee8233047c08c8033042e58c213cc6ed009f09e40278272815f01ac05788708ad31efc18483768acf17fc3ca885502721c64387882910020ebc36c91670089157e29286568abb1b8c3cc453b8b86525428cd1fd13061612279d29906a513a64028003101512563ca950289030fd43c8443f809e3d22219c1b100c212d2217c4010c1e5922216c2b7084323f426743f78302539a1e2c71f08e909c61e78270841b105c10641ff871a07fa1ddc86101e109be430826e8477164411d42ad80420ab2128c60504a10d9e24a86d0836717d40d9435d908a12021acc62506cd0c861f2924082630ee4098429790960a5a004c69900110c7e1ee832086370f84b0643199026233214ec4030b79075e1e281d68133105c04c427187020d72108c3d924350836ae2821083ff105c0ff420bad9a4a22003c17f000d0826349965e82030e34080414b8836052a098c3c70261040e4248102840f1dbc3da41c587d21054423829d087d070e07c86212bad068e422913e833f105442682ea82b30a1c8bd406995fa18da01bc0e329f500ae515806900560f944fc872107ca27e41058207056600dc06f80eb02b207840d141598e0200340ac820903de0784b2c8a33038627d45998b2d1662102c0cf41c38806070c1048b95141a2db45c8819f8bc6067a0e1c4030412276c52b8a6b14f217bc0cf41598416083440a8415079500de538820b040e0f9415980bf13f21c047388a18805701a4515820b040e05644fc82b724060f341f983f1149628ec05f8a19006e070c17883fd038a038c0158a71035202fc1048207101e39f445988bd139a42dc189831b1aca0b041618143215d071601b8a19040e28345058519063e27d20e1c0371432081c58d8b190a320c7c586415980d228ac5258159075a0fe41058207056602fc3808209003a00943908723038a070c58d8b1307aa17bc41089cd15aa2214214837f0841070e104801d004a081c1788a0d13fe27a41ea85ef1042070c4e6888508520dfc0528270838b082c10384ab143239c453841598e021c84391815914661c84103820b095629c41fe8a1907a606a43808209040e203c691808f1382272c1bf888306b227f451d83110632359416082c5226505660ac8b1305e227fa0acc00d041608340e283cb07e205620e2c815000214ec0e18b1b07aa17bc4108ad5139a1bbc44296cb2c65070e1788a0d13d20f542f786ef104258cc4e6837f24e1067e28a80cb02830b2c16790c680d328ac10480690e8e12e2034ca4b14560504034837f09e50506103854b028206d4034842502b300dc0fe4141885a01a40a08a1907e227e41058207056603ac2178701083a287c2ae83d514e1050621989da80d3082c10384ab1432081c10483d300d205041ff836f294a242ca608a7104160834103881307e60eec4fc82b30e0202fc006854d0796107c5b9414187ee082c10682071552050440983f3077627e41598abd0e0202fc2f8800d27aa070a0a0c3d3040e082c1fb8ac709fe2acc20b969280d328941bf8207041612ac1fb842504120074012802f041a58ccb6980a1000213a40e281771d5619cc034932f07e605640a085d70fb6067c2be855b0a460adc2c084eb1f6113a61bf83eb09d100ae00e8025005e00ac0e1854d0bce2d9a28cc3d30a31157610494a506de242c5b98b95241e17bcb3944ab87e212aa1b7c36f294915467bd8e368a9f0bf44ea454d8be2070a23ec77d08f9152e1f9899c886710cc1f9872113f1151e00c842a8a7f0f64726453b88020ff458f43a987a617c40dd43438b224aaa197c7830f02197a18fc31f006e2c4218fca3b02b228641e9801d005e106418f81772b3e0cbc1a187a514f21004b1b8bd686870824106837506fe167453c432f8bce242c48788b5241e241c73e8a65017e183477686390b1e1654a8a8a5124be295a0bcc5951dd9056650c8a71147658f452f403782b2169c01b817909d20fac0ac8a1914e228ac30c890104ea295a0bcc15914320cbc3d28037071a29c452183fb006e0e341bf83d3003a00bc1d4854502f21df41a1432f8a7e056450c8a71006e0e341bf83d3003a00bc1d4817906861df419787f10a8a) (q (ReplayFast.packedGroup 6 0xd4a080c101034a29642fb843d0872079c51084d514f60a5c3478a450b4e299c30a86828c171d8c3c5808089ab04040f68a1b03ce288430b8811034a29642fb81a900ca10f421d83530b5a298430f85ed09aa29ca29cd083147904060d28a590a721a442d689dd0d4a29cc2d681e30b4e06bc5308a67143617ac0d4848514f658f4179860b147a28b4522810105e228d2352c0650c3d1a464ee842503e65adc1798a2c8d171d0c2d5461f898617dc38f885b2c325bcc4128057242914e64308ff30a71172634585758ad63dca29cc1a514b11356497823e834b13540d285388ae729842c98a668a73213c30e87431a921922297c0c92259135626a85f5034a0d4a273c437087a3f443c292e289ab172453d84e714c213549e181291442185c35283d3035217a4408843d087624bc45989c1075214f4297881f14e5139e5308a7b09aa17a421e8437102210ec51081ab0c2e24bc4a085410efa27044598861034a286c348861e89ab069429c43318a2627820d2c1a514f6109421b843b0c3a1ab43238575275e13544ee81e7145a286c2f880c91f2a22e449b84e70e020cc42b983ad0fba20f226aca1b00ca135452945758c8e1ab42d3858f00ca10f421c8a5314ce29cc50d84d5101e17bc0d489dd03ce288430a86ab0bfe3d444a687a50ae91ad62ff91608d570ffc35544d58a261352356c84b0d5a29cc43a80710fba1cf42dd46ad8c3a17bc40785a7287e078c51083ff14ce1aae5228615030e1a2a2e4c1e713ba1aac26a86b4834b17240d289dd0d56135435b46ab80ca144c529461f94e64ebc43a8a2d1f2a286a2e4c617035620442c78437087a10ec2d685c90c3e24bc4848941138229842a085430efa05742d3887514ce29cca9c8fd1070a291451e837f07da4faa2e4c5ad0b9217c42f48a9a8b9316b430b81ab1022163c21b843d087624bc45989091282169c5308a1b14ce57cc2a085431f2a1674a9c8a3d0efa0574516837f0b92291230fc4cd00ca10dc2f485ef16962dfc42d945d2d9a07b48e385131405182e408843d0876184c9b08f64834b079c5104065834a28840f385b10c16069430f80651591187e30f85b10d5617e442d86488d5729cc305c5b113ba203c35686ab035217cc35e82f30dd621843058a590d7f0314afd8e708c17218437586ad0802069421e843b04ea182c30f89031556274ca0594b48d7b21844ee8a7b0d5a0694749843105e22aba35cc30116d51aae35a86aa8ba311542e8877d2726344c380851d25891ade51086b583c6286a358d28d26de543c294852b0eb212bc0bf845f02791abe3be88210e024e4a356ca4d03d21aae0d28a2089ab10dc21d94f10be21352353c5b1070d06962d881a50bf21a9c1c3452f887a10ec35285f1275e24bc2978a2c8d4f215c0d246a5943607b44ee4699a2521382345c1ab087a10ec2df88c90399177e1b5851981f2073c99588c70f4a275ca8c8d7c85c30284170438587aa52920d9c7c32685069653985df034a06cc53085b1005d06ce1ff83d5101e06ac21e843b0bd606cc1c2892f13a623044e081cd0a3229ec9ff881f04df1e943be826e8a330a5c3458a45030e299a0d9c6170c2a29ec3458a66834b16c40d98a4d03e207bc4ee8a1b0d4a182c30b861514f6299c34c8387034a1f542e185188d4b0f842f5880f035610f421d8385125e230445989c125f627f40618e7d146a14f451680bf10461c0492341b38366298234cc85314f506ce0d9886714991a561ff865b0ca6274c460890b1ee60734a0094a4825f06ac21e843b0b7e232445e81cf025e06f2344c5f30bde2a5a2efc68914ce177c53945fb814242922efc8610d1629ec2d883870c2e203c2d881ab087a10ec2ef85f70bf616fc4968a59143622f44e5952f13ba07c45268691ace65bc426d91f08d1716c442587c32686170c1c346898b6229cc34485ef0bd6296453084550d151a3e30e884b0c911a2e21b8861239d1a2640786150b6206ac21e8439087616fc499892d119222044e5913d0aea29143d288610dd609bc404877d0722541c5264685887a10e4341c1870aee2544464913c8d0318949cd467d838259e40be421d843a1b9413d467b8266077233cc1cb036a492a33bc2170ca919ce14383af060e0ad49178055006519be69188210bde2ef22bec5a70af919a690592070aa1199e2e68665a49e14fa326c28701025394845464b84324c82320c5ef088118ce1f2962a8c5f55843ce80a71d0517fe21d843d1205175e20b94508ba317f4a5d90b702ba272ca9a935e8b9f1c8c92345cd8bc611022e5c39702de05ea2e4c3012dad171e42585ba8b7b1ec449145ab8c36508221fcc8b183a059c65c425f84be10fa08cc6fb0089008e01181188acf008c2b34433804610ca0e2c02303890b5e01182d6868b008c1a242a380460a8a2cfc0230cc9001e01180068457008c115431980460c62111c0230445085e0118216842b008c10a42138046084a0ffc02303fd0636011818c82ff008c0bf415b8046056a0a9c02302a5052e011814a827b008c09e4133804604ca081c023020504060118100819f008c06740cd80460332053c023014d026601180988103008c0404075804601d2039c02300e501c6011807080df008c037406d804601b2033c02300cd018601180608093008c02440478046011a022c0230089) (ReplayFast.packedGroup 6 0x1ba16ac00b074a179c0d4843d0876204430785be82b7105416a855d02b5192611188030dc6580c02242cd90261bf474f83ef0f2e170c2e087190e1e0b3406783b70ef620e439e806e8acf159c38c870f0c3f1f1c3de80448c3b02fcad74619851a085a2f6c5232ced17a600581a9087a10ec34745c98e6e0d722bbd2070a4d094630281ad0986188422682510bba043408885738a5600ca273c625035a130c22685dd04a214ac09e439d87e2037c0e442158de20e72005c065001629b2080c6eb10120854961400b9436002c08084e714e508ee11d8a608a5f51dc8434527906a20cc39787a51af9139e21b8439138a215411891ba8203002c080411987ea4afc4098601035a148c12280251d7652743de811889bf148c122946925190e9e53d8a61033e08ee2c88a66801708ec00583a714f628840f081df149a27741788ee114690e9e2f2880f0b1e10f421d81ab0c2224bc48489c1074e0e14a83837f0efa29ec424880b09d21bac52943a7839601941d381fb2afa29ea1d3c1eb14990e8630885e507fe364a11dc00b0476077c0f083a113ba293428a83a714b108ee005823b09be06ac51044df8c1e1794407843d0876240c4e98a21081a172211dc23b14cd115eb3884af08ae05fa11dc5610c1e1794407800b087a194c32c843b074208ec4ee81df03d6288452681ab081a0f5448189d311821a5441a8e3720fa26c211dc23b0a2a078452c8a4d074f5adca71969a8743183c2f2880f0b1e10f421d863912d624bc0d58a2103c2293404886ed144d08ee30785e5101e10f421d8a21035624bc481896b13a6230432094471c6e18c452c400b9436002c1d2823b07421794408835513ba28840f08a4d05e20bcc51a951f14590e862f2881103be0d54510433182ea07ea11dca731436002c1d2860f10aa12544e2823b04620e9a0e2c7b50986205c00092f300da168422a86da8313181c0e2400b9436002c032833114f606241d084df170e067c59e44df901e1794a2b8b3b06aa14ba1d0cb8b033e2cfa0c4ca73074206241d2c06514d906260c494571586077c50343a180ca515c5c3818910922b0ca6e82f1162d0d5621e843b0356184449e43458a5606440b5936686632154198945d068a1c7c5ba434586620d145728b62868b3ee4a2e869b06890cc62668065086e10f421d8fd5092a540c03888550e0208c4198877d074215044a3893709be0d545c3834717250e865bc834717050d5628883551cea2e321aac34716b216a436d43478e7a00d20c4c61103110cc6032823b16fa17a45b4423b8bc2178c5af4189835610ec21e880f0bca240c4b6849a801701945368a1b001617842f28a610203125453940f7931607ea005c06514da10e421e800b0f4a03da005c06514da10e421e800b01ef5a64440896f2d91002e0058a73020229ec42180f682030194536860d10222154032810114d903de0328a6d0c1a10f421c80f7144250e420d86831489002e0058a4500ca29b4306843d08720cc42bb818706aa28840f083a51499002e11d880f00ca29b4306843d08760d1c1d085730cb6004c00586530396062445789b70f650cc6032833114d90e8603283a114d908ee407806514da183421b843d08721ec452285ed14c2139c51e83ed071a149c0c0823b129a250c2a1854102ba1df49f545278602019453683770832149c51045ed80ca29b42808a3d07b617b4526840100862f74380872f1b6a289a293c43d0876149a2f6c06514da203c306843d087607842b9ca210a4f06ac49e43a58bca0f541d244e189c2195a1d3c437087a10ec7e48fc512790e9621e843b00d20e941d3893c89c3149c09e43a1887210f43068bd0866322044b78636838b189c0e2423187ea181c118829500b61944238869d090104be3fb87fd1051040621e843908763f9c49e4065866207bc03283a1143501960808531025e01942b98a528743138408085ed03521864198812f086e10f421d88110b7e24bc45e89412be6150c2a0815d0efa299c51e8963074113862708a7a8c33138409786190c2e18545c6461989c20cc40f4812f1586184c56744e1866207bc27043a1902206a430c87b1148904060808a4d074207bc53d84e183d213845104619887a10e435a44e1809229cc0978a67101e06ac30e843d0876185450d85f30b7e232489e960f14890e860808a4d07421382297c1e115850e861988a6110ca05bc2d681b503d207c41d08ff30d110e8630f81a9102210f421d83a10c2616fc45e8a732a5e27721d0c811025e01945a88ac30742281a270c1ef143504be2d3812e83b74e940ed82948743144c30b85f10d3104be097833182022932097c1ef0d22186409788672b12286c43381f10be20cc435289dc866317c40d481f103d210f421d8331142a283c4f288111f7e4ebc30b87010a5e27ba198c5f103d210dc21e843b018a138449c8937117a39341d086ab1592185c5cb412f83e21a4430c8065066217c44ee88672afa19240f485f90a262ae45aa8b59287a185c20683e1025d0cc61988a928d3310dc21e843b0352031434c46ab8bf21922352c4370876234a262c4c500891a46433861e8d1f27f42f9929e8d131a2455085f116dd108e90788b513fa108c85b461f9fe6296208ec619023908fe11e823e89ab00040d2c7b5040e04446c04101834a29642fb81010b1e)))) (q (q (ReplayFast.packedGroup 6 0x1bd62f28639249a50c2370c8b524091b6e28b947e8d4b55eca97469b8c22221c1a7420d841a335a344c8612b0508f63a3825880830e5410c8040801b1d1c3b1800d0ec908365d885bf041a1a2466283d50d4a336420082f118fe1a6c61e823d116624242148c550ada1c8c0ac92091846328473e8381017e41e464846a588622ec41788c7e8d131a9461e85ef07aa0bcc63582f118fe10c466c861718aa482465094d12a0e59cc3be870110c23a0c3768c910ebe0e0434446d78dda200a36ac735132e1b32369c817252d1b4638680af93221b32002c005015d0cbe002832e84c300141304015800a0052367c00510f5004600280108d9b00144ae46c9800a2582349c0052799197e002865e86c700144af4321800a21da132c289042d08362df820d0d7a083465785bf198a07bc2188c2319b207a461e95fd120231aa106ccaf0b7e2ec463f81ef184609940f48c3d01fa55f466c820d1c6d09965d88c7f03de308c66282652a5e22cc905957d262a3362132c1e918790036380800d0d260f941908287263a12e438982650d864db4022881706c51b1e2d895968d830f9403245eb8bd61e14b3045cf895a10441f28723050e173c31996070ecd1af63a385aa8d5f3f8435792748d6f1e3c3cd817e827f38dc462813e8d6b16c427946af802e4f92356c84f29891aae1c995ea8d0b1c8ca4f45bf8d0a16fc5d88caf0d4b0bc463f869baa3e15b61798c6a878f32ec2cb8ccc83af106432a81d7042e17641e3956488a70ff46f643038e16031c4e489cb126e241c2b684e485d30a1c1f8841d035e41449ad956b01020ba4229816b243a0c0c2ea95088d3303aca7d41d7842e075c34ac4cb2ac91a26397964c8d0b33542df86852c121a142df8bb119b21a2420986831922199ca718cc48d0b55f4342469192da0b6e45a920f1cfa0b6c691468599ae1a142df468f8b1e1742342cbb118fe336420986850d130784611468590c6102c2f28683192258f43338ccd198a1a2428b868519751a2630780cb28fe1cbcab18c6a8d0b16bc2e8468390c61aea32ec2cf027d196e2f38d0c8b7f16fc0fd46598d5e207a276c00507be10342f28639019625ac4b69207241e3dcca8d88210ed61acc343870512f507e607c81f88277212421b412d89da04b409d96ae8ca748d44b6464f86023db21d1c389074516fe2df864e8ca31c8c961464faafa33622dfccd50b7e07d45d8864f050e10440ac8653187a49cc4b586508caf218c078465382b210441438d391c5e49cc4b585cc8c9f16fc0fa8bb10c9e30f463f9315241625acb5b86518c823312327cbb11a7237ac98a920b12d61734b5b8e2e8bd3086491381c1008116fe0fa83e70bd216fa2ffc9950dad17a6431961f18a916fe5d88c6b05de31fa2ddc0a70ce5168630389a68abb1f042dd435b9182230c47188f506b514e62d682748a5f1794021849d17b910f63908629035e11cc30184c32de61dcc350817f286510ee2c784398ba227da21bd1570e861eec73a80a7000e1b8c3ae43a7ac4e59921d2c40d102206ac90592072b8635921d1c3e306023db40b443a18f2e216456e435590c60bd437587670ee21d9436280a6861b0c041c58e5c85cf17cc45989c1171e348a16ac62d11d108ee2f8840d0a9a3cccb7841699182274c7b995db0f4a0604186406590c658ba017c5ad005d004e17381b6800b0014032400f916625ac4e08e7d2a2a18e2002d50d000a2882005c5a10ba1001600583a50bce004c002823b06a900161d286110016179c0d4843d0876003c16a880f07c216fc49685ff117a272c4b690b7104226f4002816916710b5e34b82d68477203c539400f801e203c16a400f801606a421d843d074a179c308892d139608ec007877d216e0b560098a7284770e94308801302ba17a4539400f8b1e378c346823a800b002c0d4843b087a0e942f38611125a272c85b85ff12da18e42df88bd037a136c0dd88851192197432d80050ca6193c32c83ff0742003c214423b80260e9430882d50016179c0d4843d08762e5c40783e10bd216fc49685ff06aa057445e89cb12da163c0de90b7104218e405f95150efa26f43808b7527c62e0a032c2d514f5004e00981cb05aa002c0da806503ee067c53d416985aa0e9c1d24013874a004c0b4823a8027004c0b4c1cb001606d40328d748027002c1d285e706aa0e8c308863712da22d40dd894312d6252c40d82d50cb610f432984390a5e1a14b4c87b3135e22944d180132be62e0c5bb8b2e8027002c1d285e70cb610dc0098005087a193c0b487870a8114be16a8439171a210c7f5439f8b1e14ba16ac55d00160b540b7865107c229ca16ac43d08760e94005948f13a6183c16a85e7102206a449e858f0a4e08ea16ac55d05aa22f400583a50bce10f421d88110352183c49e839f081a102c2038a21146a29141c8865114c208ecaf981990f9614e2328c00b074a179c16a88bd037a02fc0dd815d0aba183c21e843b291e25b431c8811035224f42c7892d139605bc53990b7104254543be870127c629622aeca4d074a183c00585e7087a10eca47896d0c7220440d4893d0b1e24b44e582d5117a242c4e9865d0cb60014329864f0cb20f4c2008bd7085218f4b7888350f4a0dfc09d872f0aba29cc85b88212a2a26f4007c31d171e003a2aec855100a20243b1878b0db2) (q (ReplayFast.packedGroup 6 0x7565e28fd11785024e31681fb012656b40ab4093808e18b45db81fb0b520d041748047175210045da85a901d6049c04982150dd60754200860f1212242c903920f106a1274b3941d586b21004307862507aa011c075812707e206b4214837f100e1df43ba95071382481c41a872f0ec21c743d1866b0f0211040ea82ad1352569c5cf421587aa0a44485920f179a1df4400821510090a46214837f0521024e1748047175210043078bb507aa16a43d2883313a627649078885179a10a43be84f10b52024c35842e9808e2ed45d485a9067606dc17483f8867713ec3e5833a89f7011c5da8ba90b520cec174c4010c1e1e9441984fb0fca1f84174864b173d13ee4ec888513a6483c20083d5179a10a43be84f186fe565a273cbfb17fe3f445f543f98b52162422083f10dce5a1c0e443418332505a19dc5a903a61622158d6f51246101c5f742278b864202112c7290e2e01120eec5e50bc23022075c62d03f607749c48625000203ac30281ad0986071a0eec62d03f6181434c802109cd065e3f48588808f065c2268047032e51e431681fb068a04f20e3c4f70a9213ea0cbc62d03f6011c1a283f1032e1cec11281c70382039409e815307f218941138e2b0c0e077429d85a92a1d0776a8786250b5207741db879121b60cec10c80ad2c8d089e3cb82ab0e4e1c54158861f068204bc2c442258e7618b40fd8047068a18941f882270392170c2c291fd027a0894278858c8f2b0fc47a5820a8f231fbc3fe833e8b0b0fc411381c90b8618b40fd873b0c4a1612113c62d03f6011c1a28171027a089a3b9c0212a6d089e31681fb0c4a1cec0238171032e0fc40ee822708e21eda113c3b9044e0aca39dc62d03f611040e9862507e21cec4df81c88e9b519c1b38b6523691cee316804703f6074c373c1710321110606a8440832f56b4023404d8bca178c66440478c5a07ec31281ad008e18140759389032e013426185a900021774295873a8d03329c1c08c96832f011c07581ad0d0106460cb81910e99011e023862d03f6055c4f5804d0b1e16a429d85b512da483c66f8c970dbf3f44669404d8c5a07ec0268f21036a072c02387ab249514ee28b85151c3d013631681fb02ae0fc40e9804d01ca14ec8fe81c88a7718b40fd81570126074c02680e50a75024e0e9804d01ca06641f880928d471b7c37380448a771a8c23d40938c4a14ec04994fc82af3e242d1824502ae1f5a2c3c71d0426161c29480a70f461b64400467b883a19ea0abc3f1035a06440cb81d503a601cc0ab805d01aa5502023d6b7008d1a063da850d000119f629182230c3e05f62308c06808f05f42f285e31992011c08cc5a3023105f60238f890c5a07ec0be81910ee505f602385230c5a07ec3128f210fc616343d286810b1e017c63b404783b218b40fd80470cfa0664a8f817c809b065c0c8805d0099143e31283f10a1e3d0426581c908830394039417d888205f23c0c5292c96161a33ec62d03f63c84023817d0c5a07ec790804708821f2c2008625282e16342c785d317ba1cbcaa2417d8f22102c6558c890f0232ca026c19107e201cc0be80d50392171405e40478c5a07ec0238191032e074c3f580e5009a11ea023c62d03f61894023865507f2181e307828b0f2a25ac90388350f9e20ca145d2810fc5011e31681fb1e42181c31283f1035a011c294852b027a039414a867d00b20efc14582b70e4e187c02287e70b1210042058407025e2dac6e64047902617742c2858d0992011a3f6d53d10691f9e3e394350fcd0136072804d0529092e12586ca8fd705f401980d505291f9e3e385890b1e21bc5ee444188821e623bdc5290ef51f8e946858d0b1e1e9449147df87e254723eec9d70a4d1f661e796528faf148c946418b81aa062a3e9c721245d1f46310946a8f9f1e943e0c72f28dd1edeab087b30f8e1cfca3747b3814e001c371925089bf168c26f4011a40e3dcc905863b179a59cc1c2876b0d0e576400847919c56377c6e58ddb0f2237623d5c2f119091e661788c72808f1f1c3f18046888338ac3cc844119921e2464e479985e231f2220c44112da0bc49078fd119051e562e68caa8a4f16a429347919fa24934220478987021e1e3c280ec854f1d141534781995a14543078fd1033a1dde4e085778b1e15da3b9c13d032e1d36039869580ba1a52136c74d041a15b431684ef04da07d23b7c17f2ad109b6413878b0a5a540439083e9082609b421a908b0fea0a2cab4873f00891d6e1ca95a48e9f183c66c44ef841a15b4545860710ba512c3ad829509de1d3a3adc20d0ada21747dc8607134e249c3a7cc5510ba0fa4b0f874e8eb33ee403887f50e821d923a8c73f0ec91d3e1f4885d2c360e6c376966306091d362b6885904191cee948925c8adb32bc106873b275e15b2326c85507e61c84413852d0f1619320c6c4c30ee606321aec743298a455c73a835d075a1eec067806f0eed1cee39d8caf0adb15b45d8473b83fa27ac106418b81ca00ca00ac18b268e0052386c7270e2a0112044c3cf01111c163a88745083e1bb4424916d10761eec05346ff8dda212473a91570e861eec053875e89af25b44bb88f109ad1906a97924f0c811bf61ec81bc8df70d3c905896b0c22178c43546f986fe202a21bc84f086d114e2008452815f02bc9fa46c990a25132190c3210d91) (ReplayFast.packedGroup 6 0x304a373c2ed18c91b8613f81be8ceb19d42208cab196a318c2f1860f0c7225b445a8f951836077c365c233175119d62208047022a06dc33a46c390aa0d6233accab196a32642f186750e5e1ac639088550ec5176e0ef83388b43183c37a456787d6062a2acd69b174512e662e8f95182911a61768c708273168c2b38138885b1c6430f43099d0630aa0dfc3dd03520bf40df42d7822a0b5caa6867c84670c2400382328613001cb4d42c7976a2edc5d097031759094eab0879b008908ce631805985de31da02ac23300b2015414a424da4da1cfc2844221844205fa095c5a90dd611a4a7e4007808e1b041298047000e1d1c25c828708220f9421a862d2a3e07d409585db0d861d920eac287049900a631096e32519001e129862d000e00f401481f4807b01ec01286210b46148c0d6860104ba088c2aa8559007a26ec34b80e48053011c1f28253082610d41cb804704a6001c3168028814b0b2c8cc402987ca104c21a81e10b46075401480a483ab0f9420984350736075437187f50a760b1c3f49167077e1822163c7550a11075601285a30859062e9078308800f001c0238253113e18b412183e50d0655841cb83b707725694a6a917b2ada05fcab081970f661b64af140078c5a0b1c0fa80470b42001c0ee818b26322edc5d186b10c6e25ac4b6920f0cd20752358c253000e01ec38842c7808e07840bd8253008e0f94b178413086a0e6c0f0818b000e01ec0cb83590e22055c06c819921fa2e8c16382cb17b907560ea8bc68bd30f94b1745bb80a211c2184d3ab0dc1097640c95d084870f94184875a8317067c023412b9dfa0a1c12e8243135240cc0c5812b014d110e2c78bdc86130e545a685e8849b0934184844307950c26184824f0b7509a61268268824701e49cd4017985e3dcc642400784a6005c02383e50c5a5694003825302461fdc41345d587ca2b2a091c0470c5a094c1f280172b4a001c2d4804707360e5c2d18122800f094c1ac8006820f329c64b967f19a5001e129804707ca001c2ea40e58a46041c2164007808e0e5c12983e52c5e188407286e30db21fa43fa80070b07160c3bd4609ac0e0ae2091c19f0245039612980e5004a10b63b385810426088c40040e5808e094c00b862d03ea0e5c1f2962f0c5a06bc209842d0c421d9c391871d0426029c30480e526aa205c2ee45d58c5a005cad2446d90160ef625784b700a24d72159c8c1241622d4907896b0ed109560e981f484a7218c02341c184324fec91340a583ea074cb41401793d6011c36088632d6e01ec00b84ad2ac256b41cb868304160ee43d985e90f8e1b6439f81970d9501ee31085a90dd61d943b396710e7e029a00bd6b7008e218c0f0819f07ca005c920843507720ef4052807a832f51249e7825304aa544a052c1ad0a46168c30080251d7613242368223038215544e782b280f75adc71581230dda1f7c23586e7014a01ec35882f70b1e161c0cb85170baa31046188c43069a30ea373c6ed043a0bdc2c782e5032d17563088ac1069d0bde3b882f68b0f31f46398c85069a320a0cbcc8b198232fc1a68cb8824731246298c5b18b2531c1a64017808e0e6c31088630d8207840d683e50002065c00b828708221d1c1e585d5263a12e4091939d24d616320cbc2450053084c3f48766802f011c1cd8863015a5adc0f0801708d600a43ff82e5189d00a6023839b015a188436088630dce00a42c381970ecd1b9ea638ec28dcb31f42cb8c788d730ae434f82b2844b1b4c112419b849a066c4ac45d58baa1de41e545d98bb2551223dc5e50bc6379a072c5290ef2535c022401781ca005c23d45838ef2160a358c6e52cb51a861ed83d919f5117e39f817f0f66117c105469987c2274c44b89d68cfb12bc02884b68cc31d943b186d9014d181e1ea80928b13170c89d45858f361b8c40545498e1a3a7a234c8e105ad082e23486a1041505f63d0817c8a770094003450f8a46168ca4c44fb8b46055a096c5e7025913c62d196830b461f1c33e44e788c603a4267446f9bfe38c4af98d1088af2154486444190862ba2216c66b0cc21f1c3d1880087f31c8409c433b8b520cea1acc7210a5a209c3c5800702fe1b643af43418b461bac16b845d095d0cee31086eb08ae55720ccc19918150ba6074962d08590b5e31086b100e6046c5e742b1a416481c156ce3729de511a10acbbb2be62faa0cccbbf17da58f46064171836256fa023c0472d89055e2378bae81d7551425882d7096d011e023862d01d5049e3088e5081d7212457481fa80ff1d0c8ab83150f9a029c00386e50ebd011e4f58047176e18b403f81fa812710044b594cf12ed01fe0b88157008e2ed410a8171008e03ac093807f0682011c075812702e2085404983d50802183c388806905220ab203fc3d50802183c1f8858f1246010c03487a50e020dfc14882ad036e06645b5837900fe0efc183818b05710ab65f9834d17d10a461c08ba4842b18b40fd804702e2183c075812717f2024c5fb85110c7225b4907815709cd05c60238bb71caa024c07595ad008e049c0b88711176a3c6c4b6920f2a0e59cc3be87011d062e7a0b8c17103230e3435c4171808e03ac04995ad0f2a2fe45fb8bfb0a22165c0938bef056219d43d2872f042a074c0c881710a1d08561a2862507e21edc08d813d0242163411580e52a95))) (q (ReplayFast.packedGroup 6 0x436c377808280fb102c6174047833e00460458047014601f4a2b82bd09fe00440268c7b199630e465b84df0ce218fa045c07d28ae011c2d480a318f6332c61c82f10dd653f41b587d1175a19f404b810d0ae5011e023801100fa04ac65b851703be2eb2023c0a309fe01f41648339199231ec60f83fd28ae332c0238c390c7e03fc677858f116a207c0dd877d0a7a0574661855b28da273c17694c118cd011e27f833900fa307c02394571996183c0518c7b07fa33241648621035e0a2c08a8001036e327404585230b4600a422f837f0702323462895610dda09cc110855488bf10a4b26890b0e5e3d04195408b8116117c18c404780fa31ec0518047063113fe42a84ff00e21cfcae944ff8272028c03e94570462110c045423190aa08c226ec8630b9d01f6266807c8153168c0544337866e1dca006c8670019132e431865087430e5c1d043698b220da2258c8610d8d11ae40b855e88b70f3c350444b87e61f4a224d5010c990d76422835c84db001c13642cd90860b321a3c849068d0abe1438eaa84c7098c15742a3882e0a8a195c3e10655109e1e98544877b0ffc21342ff8bce18d2045cccb196e330c6468c1f0c1e165c1338167011501f600880a300fa0bfc22494570a2250f41de85e318f230dc65f8cc10356184407f8cef0c7e541cb3984d109be240c2998cb88893028c17f801100fa178c2888855046204e4a2b83bd18f230dc6608cb9191603fc45a863f2be6163c60e80710e7e1f1c6be42ff80fa004405184492a1a06bc00085e30a2a144431082ff18f232fc660811507fa0bb43078c650896077c2aa8c1d0e5e1d2c88e444b822a06dc64d8cb908be1e2464544498a221b0c3738c7880fb0044051812b00fa16a4a7e83bd0a2a0bfc0508c2b0c22177c62d44438b521bac25780a90cfa11c434e88550ecd0ef61fe840107fe34aa1cfc3fd0c7d0bfe0038ba105da2e8a145c4010c420454284850705161cbc265807317ba02742c784b100ae052216bc5e507aa01a2164c3d507a6341215ec3fd080237a20d9c3d50a5d03fe30889d3118225b47b994472bb638dc31b87a50e5e060407c839e814732ac00880a30a2232a2075d43118c5028e00880eb00fa16a465a80a3186a53f40a2836a81d703fc00881df014732ac28a8ba880fb18842d496710f8606cca2f9355057a14ac291954501d601f43a495470d460ef433e82ff00660434051412b8b521baca7e80a9025612bc2dd81198d3a1d9a07fc0ff18ee32cc60d94570b5232d4054860f081632b434c852681ff32ac07f862d03f600442888ca90592215408c42c981fe4552118d5611d3e2fd438c85c502fe551207fccab002203fc28885150bc631dc65a8ba919522044205811503be06dc8fe85091836326439781a90462270c631827f1f2a0f744598d6505fa2fd4644423188860b5a08cc5a91f72046411883bd09621f6c0a282bc81ff584c16440a98a46188437593432ce212bc22d861f02fe47ea008c0a90ac2515c07f8449089611ec6418c85185e100430797132d5e18e44b5896d12ee482c9078885039a01ac008444b889203fc225846b07fe184463d85e30c7225ac4bb920b110a07340c0950518e60f3c3ec94a518ea0dfc4ac8c47049201c2235c0a922a9112e07f80a9185d112607f8c768643112c224832081ff515c054846b01fe179c2f185e1009a307c08c8cc281ff158429a861101fe18e44b584ff0a6a184431c82ed12d6137431689eb03ed1536334896a8a6b310c30797130c721cbc4b6920f05da30b43588c412ce61c046da8c2a89ff19a466f44dd8cd231c2235d457015232ac65a8c350bc6110620580cb024e0546397834081ff0ffc308863912d6482c0e68977110a25b490796af01fe06ac40783d5103e0e1416189050eda0c4c0a8434181f2142218cc2ed18cd0b2631687430b92211431182c8862b0bb461642c9a98a455c18a83ad063207da119c5230b4600a486c82c9232d048e5e98bdf0b422f9a054c123015208ca091c0a9000e14d406dc2f1113902a629a8441015211ec06d8c83022a06dc6bc8625035e31ec6428c750c1e5c4c31c86f50e5e25ac4bb8c5d240e221429387d90bb2155422f8c728153036c05481150a6a1104026871681b7045436540bb85da31ba054d4570882176c29a83fd022a06dc31281af0e76203c1ea87151996329c235852303be00942d18c29005206a439383410002155439c8757044602ec0548681192e40a421484ff0a9a0bf448489cf09ba359416190ce8153168c012862f0032048c05440bb81b602ec15b45558b46009429190871e82132411185551bc6496c978876088d704540db8ca719a6117c3408787192d117e08a85092ac21cfc22f817f0f66029c371846b0ece16a416b473b822a1c5466f40bb939e02ea29ac53518ed1b2e3a185088a6b14d43654727a1b60b248cc4535a8ae04542208e11196a32cc307840b0196077c31c872f183625b41f088b5241e421c7a0832b0376207c25d8cad0a6a523a33ac2ef18c5110639384410cea1cec00385588e7704540ef81b7190a183c60a8c7b18ea179c1e9863912da25dc45a888509725bc4af787d9017e0dfc6398c470f2e0702119c23317451c9e39380070cea08cc44e4727888219d40ef87270d861c32393c1150bce1b0c38bc4690e2b54f4b89470d85da) (q (ReplayFast.packedGroup 6 0x2fc19f96410571048eab0853b00f502a60d488b1018502962d48123015204ac05240e58f2e55841c7839701e601bc37687c7100502962d486eb29fa11b41cd92f92a76543a03dc07b2ac2082c330873f0f6500ee31085a301c9004637587f8800700ec63d803b0022000c2f080a4857b0ce409c8d02800700ec001800718ce2eb4008957d1996102c15e8c1f0496102c307869b262a145c46387dd196d0af630780c3290215dc459424b83c230e2091c7cb032d0296026808382de330a001c03b18f60044abe803b199600440f28003014a020c69940a583d605bc681408389be38aa001c01103ca00ec61c8011000655f401d81231992110c0b78cb70ce20292001c01103ca188401d85e510c630e407f8123116a483c041858f1a4627f485b87010a7a4b0c3b18767198632dc397800307ee4de20edc3912c5e1f2c40283cd2961048e205808bad5605445ee408383d6307a023c8210e024b0a01dc123010600ec28a80470bc600440458be5120250c4abe8bb9241e2f9c07f81e11781022e0918083052600ec28a80470bc60044125957d181a076c48089c113962efc9058907011607845e4424b8246020c01d8515008e102c119cbb50c1e0f7ca18870b138215dc021419787220bd2091c011032e0af40cb801101060a4c01d8511008e079443182c71bca34a409141978022020c02382332afa065c0f285e3120250c44e089cb2416241c125808b8c2210240e781cd0c6e03e404542338022020c149803b0a22011c2f1840b03ca218c09182c71a6208ccb6880fe858f16a437592c30b025b1a119c1eb19fd048e30785e328622704907920701fe149c61b408380761454091823300220af40088047007608cc0f28c2f1906178c07f874b010508ce01d80110466067c6388863033e144403d8cc084670044023803b0a2207941198c6f10c601ec65f4233881600440f5860f002200ec2888233058e3384690874b13a6149a163c86300f630da072c0e50dc614ecab087bd0f1a160a119c5110bc603fc3a58c1310c601ec60e4197aafa337a09bc1e11881048e0038ba0807700ec00380470bc600441198123033e04dc6f881970606369a09bc011008e00ec0038233024617344b6920f026d048eabe812317c908ce01d80070022067c11982c70146178c023803b0022067c11982c70d36001c2e6896d116a0b240f082ca85930b241778c1285935b7472642c7976e178c307840b0c7228144b587a5240e149c1228710846700440cf803b000e011c2da896d116a08cc16382e503c20b22172c1e105de001c609864118dd0b1e0cf82c684670044abe803b000e178c119869b05970bbc61642c985de33b2163c007058d08ce01d8007008e0b1a0edcc0d28622f6a0cbcdf12862369a09bcc8328623172045c181046500ee01d80470022022c0cb81da81170044023803b032e178c0cf8863011604da0cbc5e30c2218e44b5896d240e483c0cb819f10c64b0c078870103d61cbca238df11a4633c215ed57d1909065e2f186110c7225ac9058409024e073407c8181032e08ce2c7950e832f16a443191f080770044023803b032e076e0f28c2e832f067c64285e30c2218e44b6896b2416103450295db0f4a06040cb858f0dca089c641832b0105065e43186110c7225b40cf8c8323e2168c2c383e3072e1aec1db8f6d010707ac60a403b8022178c01d819f014a04dc431840b01961cbc3b282cb059e1bb404140a58b1e1844204863912d6482c0e6818108821f5c145403b859200442f1803b033e029409bc1e51885029643182bc8077004443182c90b6a25b40cf80470bc600ec1f1839703d602940ed403b802207ac2f18409024e03e400888630592067c02380a5068208cc39381090076065c376839b026d029620480a48593004402387cb03ca0e4420785b512da483c2f188630d8210d41d7837703025b84118424b83d6339a118cc41286230b2110c72f1c8d076e66f8c29241e50c40c58c70826f09ec4e782e4815b0b3c86540478022110c0b780470b1e02b4a6340f390ba0fa43cb8e9f2a021aec1cb83b72b5102b642e86ed07361d9c2c0842d10110156b1594c6808f004422180470bc601542888515175633040f581e502de21741f48d292dea2f743d2872f0eca1d8c36c806f2ac21e2c0bd843f0ef6442c1db87ff086901560088443008e088400380ad15163f54038871900aa1cfc07986d92bc657d40cb40f380e21f1c36c83050496076a056c011008e088442e83e9015a18b492b95a4815b110c008804704420fa411885e32622104cb1580ad000e03cc42e840b17ba0fa4316962f2b4a1aec0cb85cb0596466c847905321fa04dc27d42318022011c11080070b6a25b445a85e3097207840388c2f190a1f1c2da896b240e103411c8127288e060407c87c0844307ac11882c903d621740f285b502de0882164c3e910ba58bc2f182bd881602965ee872f014a5184165926d233108c642e816f046205ec8848c7d18e6059c60a40a58e5e1d94a3086dd295e0292145ccc10b2e334a110c62112da22d44b5920b1886334c614861108123e54af981cd18e2325c0c0956117ea15242e187c70b1906de660844719a5022e205836d01150496903920b0c4211dcaed8f730ba60492051c2ef18e1022e04591f48107466404190da81170b2c16787652332) (ReplayFast.packedGroup 6 0x1ebc142832e80f3004c65180091962331c63680790272324c2158bb3034e336c4808582834f10ac5d9885504be2fd209cc13919b650c490c87d8827304e41798bb282730bf41c08ee119ba20441e883fb03be30940d48f9511660c7c9038d65199e09f409c80ef2d0a335203ccc6d0026328c0048cb1198e30fc03c8cdd048a336c42a81a7192610ac5fa8bb304bf17042e29418848b0f445a941a7802632c4636807919ba002466381a7085a30920d3cca305fa0e044088c3f07f63e54459831f2416333caed8139286d01e6942800880270024009802318ad004e004941f19ba30fc009920918ad004e61f8009283e33746638c6d002601e466d4013a862004c4e0407998da30fc0048cc7283e33742168c251f2a22cc009d20b2bb638dc0c080f90d56315a004ccb1198e32042d08cdb0012004c6408ca305da31b4a868cdd00f2324c2158bb3022a315c376888d0732429404a824c80f30f542f7838105fa1f640d389090f0a481c14e8ccf1eca1e941228cd4802706bc658841905da31b40098c9307d60c041c6809f29ae53543c78075008a16ec1ba40139962004c1788bb2802732c4acf8cdd07fa077c6129637022a004c66a86130fd9002665885ef190230fc00482ed18da097c649813b19ba33bcb3995070e021df403c42b785a60e9212fcca3187e097c66e8cef0fb254e47e8890919aa333c2d185ec84bf0bb409d8c6c801330fc2f78cb119020bb4636951719ba33bcb3995070e021df40048c9300f33a0c62b4009996230fc2f7951719ba0bc45d982ed18da33bcb398701061e3f4466781f707e2037c0908f890c02072415b82b902da0efc1dc805d0222052403c825f00120df41b987e50ecd168642a8cb106b216822ddc24918ad16d623e8cce8b430bb4636458dac9a274c2c3c37f0315160e0ef8c248aef0e0460c45738be25bc22afc1e71885156e1788bb68aab306c6568167191115260f58c248a8b31c44808c28818f151406380c5182515165cd80c9174114ee0f48b9c8a6b164c97e414d829a0982299c7c30b8d14be0f38c40823b060408e452b99ae149e66f9539194913fe371804489f71794b3944e583d60832114c8490451134e78d845f808625b445a8b8e83af2044205805f120a1e9c3d681d681e703cc22f44ab871a193a221c11325650e8620a86ba84530c0420d87c5254228241c68e430e6e1cf432485b304510cf608a8f4081631bb41c987650ece160438c807510061e2c058945a85530fbc3cb8e9f071a0c0438c870f2b5201d436b40f382de1e5c1cb83a101e64574376880b295a16ca0dcc3dd07c62b7419f820f02ba06e445c88e505510cde380966081ab10641f881af050e035204fc3eb035e10641c6830127d6577c19e94d729aa0cdc03a809e8867231c4eb95ce871722d4907820a86c71e74b054303ad4e4a8a13cc77d04cb1c04741425790921d1438292a129bd08be40a841f243a0a1c1f589a1278a042c219806119d208ba123c0df07160864913866d051208ac04a824727e5075e439836283ab21542db409f84ca027a0e9c0bf09a6110a090c60101be0fc412b40238726090413c80231d561864af540d581aa1b4c38e80a7010254aa08fc38d060210648789533032a063c10b813d0d290356143841907e206b491782b5171203540ea83cb05c6047c339411b9f1218040eb81d30242046c09e80672779095e7c481c902da095c033805d2811095e0888233812e0522114c80906ee0dd437686d904ad000e1198003195612ac11442bd85ce0f54a6883a50532348a114c007175a066e1798c6683271f2c20b81ad07da0e3415183012ac20dac0cd87b9008a064c0ff95b7045200cc19e828d066d076e42c8bf4800708cc00181db09562eb43a385170cae32da0edc003082208cc31681db03d607842368c5083b7218c00184ad060608cc15e8ccb183e3234408860f03520f6431c896d116a483c37e95f3017202fc66181390b46332469190b703b61c0418b8c9d248e101cad58c668467000ca4a823289bf0ebc5b5434181420522119c233068230d42558007173a0bcc6164341833e000c1198c430c1e12ac0038b9d185a1454a3f8c0f018e178c2648c4110ba517431c870112da24d427284bb0e8e5512119c3410c5a07ec0cf8232868308cc1a0800288ef31bc6098c5f02de11da119c23309563952119c0030c5a104425584ad10c6116411983e903ea1d649204233800e184426f80070c22178c001840d09f608cc31c86f512d6325465283d72b9113ee5d08c6f18be31842e683db2b9225aa26fcbb719be31c4264c5150de908ce28a823289570ce40014477abe631a2236d29d2c55117e54581f488b34a74b17444b8eca1d8c26486e30e59110ea0882948883105c0d683f1050e037c91786b90da6029c04094da887f0e4c12080a12c2110b603888550e82574a010c02103a90886110964c87ef0f446e443cd9df20cdc255438f81be112a1b5c38d21050d063a9834086ab5ac44604341822e1422135c3e92482104414388270a961c841a0908b04d61d9a1a0c7212add0ce608b92b2801f0f842f1800e860b0ec4a2c43038c461b2217fc38908b106762cb819c85eb303c6208c31287630ea172d24f05fd0b261cb8354858f0f7c385880f1f2a032445988b92bca3594472933684170f841968e7d02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x78c35f8c14811f033c0c482f1173a4ebc5da83d5080221840f1958317361c04337808f1ce2272c1bf80bf110604fc1d4802f02ad033e0c493af036e320c2f788612b060964380872f019d06de1788861275e2ed42f783d519de20843809582834f218437f802f2b0609640d38c2919a61c040df80c52bca1e1464b4189831210dc642418985e206220d3c6ed10c2560c2c087010e3a069a0c4c437176d05a61ea8821103e57bc380877d1d060a420aac2f1173d01e6004801300f205540b481ed188e21849d7818906fe06dc1f58c590bde0f5467788210e021d8c397944713a6062c60841c187aa1004110808e80ff0c0403f41b7835610044088c590bde0f5467796730e021d8c397944713a6275c90388c71c6e0b0c4718c112c4e31220c4c861275e316430b85ef07aa33bc110967282ab01e421b8c5a80ff1e3c9e893eb2bbe055203cc86103da1a2437682590e021cbc03c840100fe06242f783d52ce627044e389cd240e25144428835106210a42dc86130f4a0dfc40488030b1e169c2d685b10efa3334b338cba83134ebc297407f84b21cbc344870100fe17bc067c9a52ce501fe34487130e3a09643768861275e309c03f8ca5037e32541c0854f19ae169c1098277100211f4668407f8dda21849d7839300ea2024401858f0b4e16b43be8cd719a2148416f8c95111a1e3c02940798d121c4c38e870104b21bb443081ed275e01fc0c483d5034e06fc0db855f0e261c7443080790206033c0538c3318624cc48be82fd076e5094b008c3a836f30a40818c0e8313337c0818c4080ff1a24389871d0e020964376886100fe0f540c481a7037e10dc34081b6837f1bb41cc8109911a042485241b787fe1c0404741a78bde0a5c1c98075100620243be858f0b4e16b42d8882319b2334c0db859a831307b421b8c2880ff4ebc03f8cde82d3079c615413f8432489c0e0867f0cd901fe9d781ed184e04fc05f85731166482c356807f0836335c89e8ca4827f4ebc356915700fe0ee420d87a519ae489c65284831929004e0048013027e058e11e8c4c827f04fc11e8c44827f0ce4179823d173d04e61798bb681675b3487787668027004c05940f585e22eb2059d69701b6156203cc84f0e7a1572009c0b30012004c0f380f500f221842f7813918c631c461683d519de59cca83877d0c3600bc0f68c69182604fc63585a70afa170c7cc88b31cfa0ea426d853d23e104fe634963d18be06ac30b88610bde203ca9c852118c20e3425890a118ca111c274891709a2545449788b31cf904e6430870b04fe0bb461a8cb50356102430b81ed18363e5406482c711665794644920b240e1df46268e370dda0e64167952c81eb317448081ed182901e60f380b303da213c14b807918ba12e46178c1518ea1c2c45980c92416579489e877d18fe14cc2d382eb0f860d1c39b83b710021dec27f407980f231343a1825880f30a5c2f782ed185a318403c945718d501e61ea913d1182483c62293a30d11004e00481e7001201e41ae81ed0166004c2fc857d1152218407a84b918fe22cc905913d18ea02c462340f5915203d4644812385da317a07ac5f90afa218407a8c63183632bc2f88f95116e251401786a706a632b4654858f02ce28e207ac5f90afa22a443080f501620bb42cc8c7118d61ec424140f585da3112059ccab18ce0bb463d40878cd222ca03cccb3007331bc1768c82802730d4b598c2c80130024009803907ca218cb0f8c56807b22cca7a403b90ba09aa01cc009002600e40f2886303c2175462b4039998e01e466d85ef101e3204004801307ca29a461f81ab081200ec5d9842b01fa324c1ed957d19ba185c98a88c11186231c45a88ef241e23d44eb952f184a218c22c8ca305fa238c13e8281050602cc01e80a5199e32f43c285132cc21c0438382b9056a02fc107813f064e0b14043803902c620dc36787af0f52197a059cca3187e102466a94370f62074416883608077320461f8409198e01e466d85ef0012004c1f2803b192602cc431839703d60e843418c2519ba0edc1dc861729aa048c6518c3f19aa50dc89e838b118102ce1f2838903d619146128cdd031605a201dcc81187e10242f7880f07ca0f6c43186c103d6328c61282fd0166337407a81390076333caf988bd18ae273419b958282731e1401d8cce81eb30fc30b8ca305fa0f6c0d5880f19aa50dc89e87b1065a23041af88b5241e238c18e86fd2cc209f49bb40b38d82328c6408c3f081206ac1f2819f2b0a3354a1b837f06b644f203cc009002621741ac40138012004c03c81e510c6078493383b11596315a03cc411067211b462b401398da32040098c3f0012079407a401398da320413f8009198e06ac20488630026324c1f1839708562ecc0f5889f2b0a30946518cdd1f2a0f7440886171166482c9038d652bb638dc1ab8078802706ac204827f002602cc66d40f585de2eca009c3d7081209fc0b78013199e328c17e813919ba204407a81bf0a922eca09cc16f199e067c0c48cd52d2a3092059c2c7184a0bbc9a04079859e20da009c85d07d2586c62b4009998e32c40048013194601e4224825719b63374059951f187d02ce1ea85ef052629a4a6896732a0e1c0438180b3192610ac83c8bb3017e037c11d8c2481670f5415f83810fb20dbc484823524160e941388e370166) (q (ReplayFast.packedGroup 6 0x3b6076881b0c5a567c0b48c73174632140c885bf050225b49078bcd0efa027cb4d42818bca173478d836918f6163c2ca8c7d18f214042e88c1482d30bc45d2828112da483c5e6877d02d10a06316881b032216fc1b48baf0f3a05a604f80da81db03b463a82f1174d03b6a8682810bca206c316816917463214518860f01da0dfc62382890b9a3c6c31c828318f6145c3ce8c7918fa0cec2c885be851325ac9038f65050b09b4b4d42838dda2e8c2f28f1b0b1e201c325969a81db183c1fd83d50bca40a4af780ed2c9a1a1c48486f3240e2f5c3b587af0da905a62ad80db0bca09b47b289d313b2483c44282f102d22e7a09ec625098604f4283428198e60bc45d2427785e6317a138c33b191509be0718723084200da135cca319ba1ec466a425fa97e4baa12cc40d0c2e06ac40788351616274c128c29911c5041e3028106847b274c90383a6846b133c94a8461098902768358a85091a418204bc09d012e00ca0dcc1b90012089e0718ec6837306e400482218c061c7c155421393a623042a840dd8e3e215430188250f16096c3929619257205fc06e84670eb9082e46083112cc908167d4827a840318840b8859e838f188415841b98402324c65881b9038e00246128ca30c061c7c42a825b0b6a2092101c0710db221543a8420182ea00220e8c8550c061c7c392860b1049071e0588c5683830bb46ab41b9938a00220dbc621055902c642a80b0834f3ea42674189830e549c89e4107820e262a0b1c1152669058623184f682ab18a40d784c3022a4a042ee401582c20052097c627022e5562083c62101c206b42618251038d03d642a82a88167044401940a587020c8a03ec8bf227901ee144940880f3080c1028d6480a7103403e404187c20f7c609402f87b60f8460b402981421bbc25b4013909250fa006c3930bad0026004801300a6003401493af18f607a461c957d03e22eb466593150d823274460920f116a185c2048cc907ca219c0f7802f183e330c2f995f3191a1a0c1cb807b076e0ee41068187041500a636081f103d24ebc433957d03de00bc03c8029181e2e746208c33187606a42f8952f1166010403d80a5186205ec0598c3702ce144c4d94041a40e204430d820d0c261484ae7892f0e5e12ec282402990ce07c4360957d03de01e403f93af0c2e010407a80292a5e1a944598c75241638dcaed913d01f2060410685a706a63b3c11387390c3d00a607a8867275e07bc0f881e90d8255f403c8617008210340178ba7175e041c2d3807b014a0d4c0bd8ba502ae02cc5d585c305fa1e14196844700520c941a890f6820f1b045d3840d041a4b54b4a87b10a6a4bf45d28bab0b1e0b2207ac867275e07bc0f886c12afa01e430b8041081a06ac408802f182a2e6c60c8c21262a230446389d701ea169c03d80a506a6305c0598c1d0b860f6c17e8513088e00a447182c1231503d660c840d041a01bc0c395cf0a6a1cbc1dd8c1c80f34ebc5db8c2919be0f840d38c5a80eb31d43d88c7e80df30643d88c2280832ed46138c8325f6230445a853f156a32540ae804118b1014e009800900ea03d403c8c6703e22eb402981ef183e332489888b32416219c0f4806f1ac630e203cc0f500ea014c0f781f110ce041c6098ba102c631bc03c952e820f219c02981ef095a01d407a81071f2a22cc90581e9005e01bc6b182f4820f08f460840f580a6219c1f485f9248204bc1a9407580a612b40f78431199603d4017807481eb07bc2188c29095a219c1f4816f040257d4920877d06fe041a03cc8b3241638dc07c806f8c361d1c225850a80a707c40298c67031231ea029c1f103de01e402981e9185a05546174053818e219c029806f18ba320c25c8c1517461c2c45c95e5126e1df40178c7d287653ac6398c79072e12c2037c40d1022031c0378c1317421a94637406f835609fc1778bb5173617bc1f0870b1cfa579416380f511661df45d2839b1aca0bec0dc4053903622a40298c4701ea11dcabd8ba080a73efc100878b00de1b64387871911520e6ca2d805304b106261778bac82c707a4616415585de14ea07ac2ef173d01e6abe8c71190a0bbc5db407598e2337c64b8c292876334a009c009002601d40b18079047a3142067c433227901e614393af2a3e1d1c430823d0ec61c0462c85ef019e59cc4e08c2b240e482c939853705ba142203ac009002601d403c407f8dc61c743b34079995631ec07a8cab07fa4ebc66481ed183e218409d802f1996330cb1e8c8d07d601ec662861303820dfc0c589d3106a4ffc7b2872f0f4a327403f866080eb0024009807918ee01d40aa8c3510c22ea49d78cb3005e078c6568c1b018a54bc45c8937031232a4a7587012b0631320c4cba9275e32cc4308155186a078c60d952f1166481c0628485196a102c375812b0ada184c1dd87670e5e1c0441b826f2bc905560e58ba9275e32cc2f7813b005e1ad42798cb5195a32a42c785a7262a111c2b688c10a42250c2a1854102ba1df43c28c4d12aa322203ac0751899023e1f082f880eb4ebc65985ef10c2560c38e87010dda160412c93af196607b460d83e1005e05fc6568075037e3224af987852aad01d61c980750ee2200c2c785a70efa1e3c6578451191101e6004801300f2023c623808f02a9033e09d8c5a811f21849d786ed019e023c6418c2f1746) (ReplayFast.packedGroup 6 0x37c89e835518b900d6424858f05821b943e18347006a1bac39b82531001005e2f28c2f0c220ffc518862d09360b5ca3a896b12da482c903920f09f62f343be86870552321400b8bdd0ed61acc37986930bfd0aa61bf8849032231d489e8c7f188e1f0c36b429d800631fc16095390a0231d2114c2c106761b9204bc0970291076e4da81fa832321243ea822882a71c04147411f9a3e18c4a59407f872a561202ec1ad0389012e30181da8053012c014819118e500a6025802918ed012e02e81e5009600a4644405d809600a402e957d19110176014804b1912104c431829d07ca10d402e852d104e1e2c3fa876e80bb00a40258c89053a0f942098863086a078431981af023e132c39186292ac60b7403f82e90ece1fa40bf94150fea182418592b900ba11e40a9429d8052012c644829d02de05d40018c8d03c2340c6488ba518be305c64785150c1a030c2c882e4853b00a40258c89053a0e6c624429d809600a4644886303c2047c31481af053a1bb43b387650e021c6c39782b905ee163c6848915033236b46ff8e6519e5013e139804f2a490a760258c48823f323464a8ba5192e190460b41018b520402054c96d06d1012ea86804a80b31ec402f404b8052012c02c81e503be306a02cc04b0052064402c9505183501660c88c1b196a102c65985e517520a7410680a91956016428a8c63140a1e943d8811f193102a614e80a90c5a113c2ca86e9195102a620580a8853b000c1a29479027902a65ee872f2865027e2c88c208097012c04f811510aa47f45fa409f809600a40548003018a07946598cab195e027c656860f0d3224041b48f6518c625b464c83eb0955027e3ce860f1202003c6319207013e090e7b28c988153012c2f38029018a102c0f280a8818b079465a40a9810a18b4ab9872f17ba113c19d821e810b06bc31482b92ae5020e28b8634809700a402580030bce02a4121808317622ea44c78baf0b22017c3d88ba70d8203d2041c60f0006020c1368cc518d61454a3f40838c1e0214a40947f0b22145404140858816179c316829d0b22020c28a80c50b9a032c50289710f62228c0424083810632aa14ec40b0c1e179c3168bdd00be18dc3d8897111460a7428a80c5010b197404285472a020aa4630429d98ce32ac3608c9c8487090c0c88ba884870b143208191195502a600185e70c5a2edc6658cb519b21454306947f0c7231c44b688b52a5e337c42e824318b501563ce809e809706d4025802900aa02a414e81911969012e31481af087a012a14ec40b102213342f381a9041a0b141f0829d1dda2f7402f804312da1cc439987a705910a76316858f0b22165414e82d30322113a169c7230c5206bc15c85d109ce0b4c9f6429d853a31a2162ccb30323104c34140a98c5206d40d782930096083430680a919be0b140c882df8b22334a162c3dd0bce17f40eb8eed12da22d490794830c3a20820ebc58f0b2a174466040a9835e06d431482930096083413f881108160b7c16280a9029f102c408827f07ba179c0d48eed17ba017c021896b12da25dc39887b10e12359445a84f903ae053c0dd40a9852618b42c7844f0b2202a41cb8863175e1bacac6880a858b083430696fb05890b7e31481af05bb0ae4a1042d38002138202ac02900aa001c63881af0c5203b419d828b176e3304a42851712610646a408bb681db1ed415c85d880ab06bc0da8629000e012c2668191067600043da80ed18de31841f0840b0c1e20442f381a900aa2f7402f863700861cc439987a912da0b2690784f9103e1a1c36840a987ba179c2c7821f0e22104c1f1839710c602a4a5b962b0b0a0bec3be93b681db06bc0da8629000e012c307833b00021ed407683dd0bce015422f863680ab087c20983e300a903b6076841307c658aca6382c5a9022ed2076cbff043e5202014c02918e65434162802901da077c60b42c5805203b41628003192e323464882ed18be045431482c90d863252164c60f1022179c0d483fd001e481c6248bd70a361bb439781b3058f142c2b193f080eb038c39194f7006d00a601480ed058a01d40ef8c1480eb000c63d80752a1a321203acc7f0bce06d416382c11dda248c4b68075116a12e41f595010956320a163c79d058e075464142c78c1a24040078c5d240e027c7b28c74858b058c07642c198fa164463f42b98e7e130c235817f00da1184ac841bf8dda12720c6cf9518d5051e10c80368053543407680292a0211a40a395050e19051e1fe88550f2e2fd474f833d07a6179c307872f0eaa2f74b26858f0df100a60768029028e077c6144147805206340768cdf18b60e64376813f028e4292014c18d01da06fc0ef8c2702c6000c6118115005201bc04f86b70a1100a62f2805f0b1e165460e8029182106fe0c680ed037e04541e9860f07d60ff4284872f0b1a146a0dfc2b90d6e027c0df8c588573045428442ad8b5e1962155c5e50b1e16442ca8c210cb230720c6c0ed03be03b40c6870c853b1744632418d822a0bb41fe8163000631ac6378c6718e2183400792072a7a146a025c60307de44fcb0c95a100320634025933285231ec450242898f7e580a0c5c18b12d90a0e7b29207001d05a61ea83f681db03b40b44281859a54042348c8482d305a41408ba3174a540406d42818f321094316950503f905a65da82f11905))) (q (ReplayFast.packedGroup 6 0x340c001863706d25bec6618c21120231a214cc00305030a64611427987860522121c48b23b904d6b8293b681e731847b28c7081cb090c65a403f8b22165465c4035861e525400340199eca2e9a003c01907c6001c3068017005218b41cb803510c6039401f889f03d61aec0a183b701e60da431b810d0b1e16543ce880b0dd6068461b40f392d625b49058135227a149c7b68c18807f18b40fa803f07c60194086836912d6482c90380f318663d9462142659996075c61442478b22330a0d0ccc12a72326a0c8c96b12da482c97588b5039a48fc53b8c2919be06140c18260828717942f38c26826b31047b68c0e821b03b461d40f3a27a0d3c5d340878bfa130c088810d0b3e0584019403f90c60e5c1f195bb076e10d200cc03f000e005c014862d04ca0064043850103ed021e0038017007e099409a8029003207540a180f30b2a163c2f2860d0c5a064418181a1194e326c60c8cef010e1bac2e896732de2024426d819e83430fac1ea9539227a061c61488c10b0e0ef20c8c017000e00fc132813508d254e413c41438f3a337ca9c8ca5071a140461380870c7a05749f583eb017504d60148017000e00fc13280190c5a0b140038029002e00fc132862d032200640ea8849048e0b242ca858f03ee15840d0862d25463c540fd81430a3e04d413cc2ed18c104d62f2880f0356183489e8187118212a4856920f120604d4b39424783ee0bb41818c6e803309e414082cd0bca0bc4079858f0b22165416f80ed175e32e4677838d0dd6541c3be880b0032028462940f385e217941fe860d05ae4aac31f82ed06fe061c5db8c5b18e203cc653824718510b3666882cd19bd0a0613c950101ea03b414082cd8a9a0da213cc60d0c5a0b340c8884904f217941ea82c90b1e16442ca8c9f197244f40c386eb11820ef4907837f2b6a541a164c5e507fa4aac17681870276318213cc5612df633442f082c884cb005c01f800700520994621827918761e740ea8c4105a6165461b86eb05da30b41788b9d18560e642fd42d387aa010c176870118563a0c61642798bc20da44b6920f05da30b4a808c412ce6541c380877d06110996014803f000e183400b82cd1092310413c8c3b0f3a09942ca8c370dd60d8c1cc8c2a84cb179424d896d05da483c6158c2d04ca59ca13cc5e506d225b490782ed2ce6541c615827918590b261fe92ab030e545c65242c5860607da01fc017005230d42048a49000e18342b0862d058a32cc2f282c90b1e16442ca844f19521bac1698cb52a72326404685010f4a306c419934526560f84ac3803e85a71bac424836307323132164c409058a32cc2f2862d255652cc0c380f91932064465a953d12290b16a8080f5059a0b0664c9539196903de1f680f6853b028413dc6f104f5084e61a913d1931067e64e9539199503b664f953919a5026e0718684800f005c014809b000e30f407683e32afa067c1cb88630d760edc66b8f6d04250a66662829918d5067e003819f18450a664808cd6833f026c003802909ca03b6316885d01c9012e90780fe800f012c0038003013607ac00b8409034a03b42c783972ac2218c2c2814782fe094a076c00302ea34240a340078136000c0ba801708121844316957d0c424a3c076800703ba067c31b896b05622eda003d57d0c224bec46389d70006001c14c956110c61cbc1294299a88e028a0cfc58f000618445db85190899051ea5980f90899040687980448097026c00b802910c6000c025819f072e0f8c35d83b70582040462181470b1e0aa42c2879d276e1bb4405414780065584129872f028e2452129c7630eca1b64036414784a656b414e407f87c601fa04dc01700520a642b68caf028e30f4308809b18460b1466b82ed001e31ac334813b19b10b16a80818a81370bb4635809b18a9051e14c814719890a6e1f0861129664aac31b924f007d0a660018147802e051c14d8caf0ada0b140a68299136a308c16d82138426336214cc14d058a0884164829919b233bc0438bcd184627f429e8ccc85935adc0c542c58442335a0a6c4c30d19032630883e10bca18dc064814d12d90ace1f082b285330a64204861105ae18fc176837f1a1e03cc6e3417d89861884ab085230b4617f4012817d00da01140bf897e853700a414d42c187720eb49c0826c828f00a40a38016855330dc2cb8c3a828f0a6c2b68d2f05da346c0a38d24853b17942f38ce48537455472a8107820e0a3c40b85d90e3605fa14cc5e50cb5094e2f285e11a69041e1f681068477076c0fb41a5838a0f240d24229805245520c5c2ed18d5053645a80148107165c04140f387d6062c24d401f87fe0f5430881ab0bca203c2c8836905ae4aac4b5896d030e060c9078383179a13ec47c877f0532007a064c6110bca010c31b896b12da0e9445a829b1cf90306064823a807f01ac0a681ba802b0f74a4180c1037600fc00a4017802e31ca072c22101ca03ca00bc017005230bcabe8c8510c608a463f9539113e31d2114d57d190a218c1cb83e301ca320c2f2822903d6305435d83b71eda03fa114c0030c2228c45d1800718ba13b419d851718f100d620a884d0d75005e014862d03ee00a46178c772a0a320c00b8035190a0a7463b95051906005c31681db045100d663b95051906005c617862d032231d401a95ad2546076c0fd8c7f18f6) (q (ReplayFast.packedGroup 6 0x4aac25e84bf00d61acc082404b80963f42102c6f70e6a23ac4cd41a387ea068a00fc01f03ff23741b44069880201a20edc40d081237820eac8490e8a390c3dd8252825f145409741a193a623044b681350c6d064e17e83ab2279064638589c102d2010a0c6c40d0bce383c70682db13a623044b68f73039a15ac31b41859022165405a417dad5e0b3cb8940999022103403c809882d3482c90381358aea576a046c381011904c61029244825f199431c410f91e2222a086cf6523fe1f6205ac0430e1202d2083c32109c503ae26194188133576c0028e36811b061c1de407d90ba490201ac5e106d214849ed4015802a0c3c0038081006a18b403e82ff03ee105c14381ad079901f6040801507d60c3c0038287006a18b40468099270208bc001804d1a7605a41818a630e0201f40c682c10a5640a41ea88211382272c9059207120e18ec31b91151ee6064a03ec003187a30d407b807c817b000c69d8c39187a31046218c330506303a04cc08d002a0c3c0038081006a0e3c8aa408d861e12b40034081806a0c3c003862d095a07ea03ecc430b7a30ca00ac30f000e4a1400a404181d632aa00ac099002a075403e85010082332c2a28cde8083005404c81d500fa140414c80810b2a163c01a80bd03560e34180830f000e105c02680031a7614c4408840d25d6064445989c10c7203d402088210ae21bac04687a5268a3dcc99581850aca060c4e989d7125a13e42688261183d03d66648c6f1f2a309a040c035002a02640ea807d0a0202f4026830f000e12b42988081053502f661c8c41185a2404607407d813207541878007095a0054001803501ea163c05e8595020e14ac0cf82c1034204346388ca700fa50c2086c6eb061e001c04895390a2a0ce45d341078462310caa98c32817b000c61e8cc519b2335c05e8cae81eb005404c81d5009a000c01a8d3b010218dc6218cd915ce329a04cc30f000e4a1404c40c1993a30647ca8c60813300540ec8003006a0c3c00384ad0132310c65a8cd918e2064c66983ff003e4aac66f818701ea329a04cc30f000e12b400a8003006a07643168081089e03dc04c81ad07da5414b7d80c1082e0c041c6830d0f7207fcad481351e7d030600180f7033e043405ecc6b048a328204cc035002a000c0ec808101ee0c3c00384ad0c5a113c69d8099082e0c041c680f525d60a644b582c48133000c07b819f021a308c63580c1194102061878007095a005400180351a7618dc4b5896d240e483c0409505046210349558f7303021e941b582c1051a181c2954081802a000c01a8d3b0c6e25b445a896b240e0c3c003810b01a654e420692ab1ee606043d2836b1832067c7ca80f2802b0c3c00382f5002a0c3c00384ad099a00d431680bd0f3a076c04c810f0102099466c4081802a02f43ce862d006a0c3c00384ad03b60264087858f026205ac083830105460b4c23080810f7e5802083c2c1025e1654083416b987a165461b41318f3a11542e882d31846303c15195391831043e2c78221061e001c01a8c4119ae14ac2ca838d02d632fa04cc17d017902060408301071a0a8c04c806d026243ca05ec015061e001c25680350c5a02f40c9810f043e08ac01f83c6843f005405e8221061e001c256862d089e08342c88c6905e62eba0c9c2df19b1043e1878007095a005431680bd089e00d407b82212df6043c186849882d71bac40380cd1e7d043e07b8107021b16440864107984631ac15e8ca081ef30ec2c88c3c817b0c3c00384ad002a18b401a81690326087c07b816b28f202f42cb8c6905e6041c5d740bd98ca0bcc5d580bd01c200cc0878149012a313a0c9c4ad045607ea0b4c30f05ba001a097cc6519360af460e40c9867632fa00ac62d006a0c3c00384ad04760c3c00382f5061e001c01a84ad002a04bc11096f9099a0324119816919a632d466c801f18e105a6407863712da483c4b5920b061e001c20696f52bb61e940c0836b05820f5427d8bcd01261a1c65080b5835618dc4b5920b12da10345ee96f51c6e576c27c86f30d661e9c2b786cd127a02d426040c984425be41878007006a12b400a812f0c6e25ac6208cdf05ca032200ac2212df20c3c00384ad006a15841538015032603244078233035618440c68637255625b490782fb196a31c4653816904a20b5a17dc18d023d08ce6168c43186a0f7c02184010e022f74615872f1b6903266208c6f1966337c65283d101263c6a00ad6f90466010417d86110c6e25b445a920f104200546148b8f18e10056b7c86110c6e25ac905896d03560104407840d002a576c71b84f918c632b460d806b01910bee0208c2d1886134c6074233988232cc00a8cde845702f407b80e10456043c119429b8286337c65a8a7718520ffc14d425189f60d2c1284015adf2184431b896b2416576c71b806b081a25b445a8ceb00d2024c1bf95ff1832327c520801518c10be6316833085bb12b416e42f59092107c3a292af04a50bae3a3955c85d30434b728342825f183469d812f0ad90b9620b83010c85067e001819f19890b061608cae85bb00d48aa428d993a3184a188ca4846308c461c418d87fe101464c410b800633140c68c2281a730e46078f95185902f6146810b098e034c05e4117822e1132169c5fd180e344c27a852500d90b362f385e3183d0b26af6896c858b) (ReplayFast.packedGroup 6 0x2b60a180130ac22f7428d859513a6483c050842f2df6026c65f40a180260aac6134061990a30542178c8280b31c7c42a92c28027011cabe8012808f018400980590006011c66c80a118fe07ac66b82812bfa308a050c01300b2011c030800319b207ac3088003002a324466b83db081a08b41408c23001e482c90386c1039e511c15b8ca080f70f6c10f40478672004c0f58061002601643088047199630a466f800f1202482c638913d0d82329a023c01310c60054030804d00b2184403d819f1992103c3608065072200bc63383af030a4bac65b89c1008d01ee009806100b2184403d840f0d8201941c883af25d622cc4e080f52862003c609407b80b254e403086110a4e306463a8669001d0186009957d067200540098059000601ec63f8c91045a3364204881100c232840b782030d86333461186e118d501ee030801300b2072c0cf85e302de0ba4076818706d225b410186c3116a0302030d5f50027004c132806100b2072c3a180ad19664a8409d8213117e0102009c061250a0184001801318fe0bb409d8c6a802700540308013002e0bb409d8c5e802701640308611079e023403d86270026155a03dc13b00c30ce4030406782d257fc1bf806880c3005402c800300c202b40338ccb19b2321465a8c9719be0bb40ff828318e2334c28881211981019e056804d00c201640ec801500ce32ac1328c89196607fc1ed8cad00f6318c0c8804080f718046558f8902420e74654816d0a2202cc0584067815a0134030801500b2000c0338c7b191a331466482ed03fe0e7c6338cc30b2a048465b4067815a018402c81d9002a000c05e80671922335c1768cef050631ac7e88511199a048465d406780b2076403080ad017a013400a861102520bb40338c5f02fa04142888c8f0242322a033c0ad009a01640ec8061017a0bb400a83cf02fa0e7c288858f02d22424a52837f00ce319462286eb014204c2033c58f0a220184001862d00ce00fc24c80a10435019e03d80df0c0204841ce8c4f00ce025447340bd809a0164001801718fe320c1e781ff18fa02f410f8c5c817b18041ce8f8902da04840598c790a2202c61b68508815b080c030d35300b30184abe806103d602b46218c3900c2303c02c8c41017a24043608c2c80b302b40308059000630f41f4803b01a622cc9038f6500ca30ca02cc06103d60184abe80ad181e30bc61c80611886218c02c8c41017a24042f48c2c80b302b461c85e3000630f403095f502de30cc07b8058815b0794030c0ad016230bc03092851885018605680b1185e00546188c35000630f461c8061021a30cc220842d185a31041108c37087e30aa058c0ad186a02c462182ed027630b2058c0ad1872178c00a8c31186a000c61e80610162310417681ff185a30ec06f83f1024218047c481c902d605b448a80b32a7902c61018060815b077c0304097995a07fc65940618c5a07dc221821d2a1a018404b814108b602b408a862901620aea0a0ccab18c6306c4808cb28163000c140860d0e1a11a418c83fd05da0524637409780c2584c00a8003012e02c4655826518c6306c65a8f95081622cc45a920712da146c0bc88550e5e03c465440b1800611a40c5810d002a0bb463080b11889025e15380b1188d0186a8686c308b6000c08a8629057602b40308caf1846335c116845319b21d2c307814080c318a408a845b059a18340308cab183632d4659874b001e06a4408840b13a625b428d88330c6e1cbc163406180f60454166801507fa025c0308ccb19be14443a5963d1982242c6698c5b085216bc05092450d02117420c867680c306a43068629022a204408680612c6e0a642178bd70c6e1cbc2b1850b0976523c497890b054610a2030c07b022a332465285110832018465f41498e96050614d9152812f01ec08a8c2904f6043460c841900c319540ca818f00c2025a056c2cd000602b46578c2319ae114c66c82992e0102b608a86290576116c166860d0c7225ac4b69207116a06fc60d8cb5196603940de840b019623c420c80bf028202b432a8263029106fe166860d0c7225dc442896d241e22d44b5845b07fa10a40df81a903760a64188828d19bd06fe6148c2718225c4c0df882085770b340018c7b18fe31dc60a8c851906043c3068401035210bc4089637001e18dc39782c717ad0a9e63f8c77190a043463a410f92ee22144b6845b18ee3054642810f190509ee60f85111839087600380291861086e10e827b248a086c238429b87a606a414d828d054722cc4e093d30c790a6e1888313297504d64e988c112da04d4776429987b225b4b1a8976851b102c40882ba83b71c8c01b81db01c641e2059c07b01650a0e2f2880f07fe18440d583cf2d5e18e4161896d12ee238c90788852a0e0c4ca5242218c1a088201ac5910069020e2f0808284cb000c657412b867604aa11dc629047502961e780a4845b000c66241db84de08b20ecc3ff03b504460ec800880fb0fa403e40d182221132026c04d0011001e187800680f7034403d42618c2e13b20d9c40103650946201835a848b21543ac423b835e1382119c51528fa54ba0adc84d02b508be1ec822e846304944e0422f8bc2059c115c611059218da110c5110b2a244a034c60f00d1087e0c89430820b20441ff81ab06d214842c8896b125e18fca3a8bdd1246)))) (q (q (ReplayFast.packedGroup 6 0x1ee0a78bb5175a01ec5d04141820a395436081410df65adc0cf41419caa1b04b5b814f2a722e9a088d6b7029d041e988849500d503262778083838a000a035d31100d6041c0888141010631f400b84cd029213bc6418fd1038e2702041c06b020e050420681110c220d3c46389d7106a1cbc00380830192557427740c981fa4cac3d2834f118e275c7b28cd10bca0bc49918cad0b1e00fc0cb8c9e81070d3c905896b1182483c3088369010613bc0648fd104e105060828c85022204141a7920b12d6334c308810506d2099c277811f86760a2a088c003041a04440a080168223000c0a9820c820f01ac0888131020e2ec420681dd023e0cec3884107802a041a088c003041a001c083cbaf174a07fc5da408b820a179c2f08d0a80d70be4001806b000e053c04580fb0df6054c11640fb802e31ec3338c1481172ebc5d88ba502422e6a035c0030c2206ac2778111029e2044206808b02a631ec63e8a310a2a17342c8852100e23f540658a05024e08e44b6893d0d521c0437b87a700d603ec0c189351286074c083415382221bec1239322811704440a7840d000613bc5d78ba30b22022a0a7c1051996321437d8bb6829b04146214149881a204430881ab0bc2164429096f529662f7449e87ad01f608120a0cc7d03fe320a09ac105185104c60828bb68247041464241218b2208ba082c105029a004a082d50d020902a645a80a8821f043c60d853f1955044e63194811835043e10a8bfa820b55f472a40f7850e0f9492384b5044902060408ba481eb09243e4837881e31d04316967b0a11037e306874e81a70e4403284df08b103463758920818718b4059d4e303e902c637584550b5e12ba056c0c32be63712050c8b50df90236168808c804b06bc2fe825d004a148c2d184f104460ca204dc1ab0325023617e84050311019e30188132c32130c068820080b305540fb40538812203c0d481cd04160cb201ad13d030e06ac1e7838105fa0942018c0e30e560fcc917402f82c6004a00fc015003e00c4017957d192d00be009801f03d605d40a18031002a305c64a802f0c1a133401a84dd03ca317c6188185016a322c2c785910ba2323a01ac013003e07ac00a8175006232540178c1702861834266821d002e54e4643840f0d820e440328c5f075e053c0c292eb0b22026a018c01f2afa0ce4009801f03d600c40ff803500a630a466981d70d223bb2029c013002a007c0f5817503fe218c02c83db0286133402980b502d222cc4e08821171e0282029c013003e07ac6098c6905b604d201ac013002a007c0f5803103fe218c02c80350c1a15846078c43185e30ec6168053007220d439782db01e225b40b58eec807306a4407823c806b079400f40318026007c0f581750286005466f8c27190620440d483d90816218c02c8c6f04fe07946208527081e0e4412f88b312d657cc37e817919a202fc2868cbe803f005400980391912007c64b80310346077c64a8c3103f20ffc1ea85e5002a183400981cf28ea23042ca8591241e023464540318072005400f8c9700260754114401f802a00e464480130c1a1334018806102b2317c1e881df186254e46438035192a17940c28067003e026e64589c1011b0ab464740358026038400a871f078a120414a84450efa154c01a8c8e80c3004c00a80172d6e048a018c015007232240098c170bce0f4c03081d1192a00c46189539190e023403382e718bd00c601c80150026322460b806103a2325430681130062317c173920727fe3d943d28c872b3a3122030c2290073004c0a6803880b31c8cac1826e80730164009860d099a02cc01c8cb5186a32cc2f283db03fe32b403096b718c6061405a8ca902d227041564061807202cc65981ff195a016461a8cb52a7232641ed85e50c1a004c2668c1b00c202346318185016202d2046d20903b5018601c8c1b016632cc0ff8cad07b6179402c8c35196a18342b08013099a01846318185016a1a3c0c640398166016400a860d00260f3c056803901a6037c621808d194e026c62d40df8bca0f3c00a80130c1a133408680df01ea061405a8169121227041c29673179a1c04189825901ee1cbc2d240f79936026c62740b58bca203c30680b481eb04340098159002a318404d8c4481bf004c00a8c33013630aa069c01300720054620852718b2026e0ac86ed04820e4c139804f1f5211d201cc0130072026c64280bdad6e11a204dc1ff0bca1584009809b017a31f467781532ce502f62f283cf002602f40698cef073e0bb4156859518c9034e2f283cf0c1a004c2668c5d030a5a8c1708c78817b5adc009409b985e30ec18a8015002609bc04d86ed02d606ca01cc0132d6e00e2059c059002618b44e281f6815b18b40fb80598026538c02c403182261074018828701c600dc0ed82af0e8209e41714059802623ec0ef80150026018402c80ad196607fc0428cac8163163c2e88ca8815b00540ef806100b202b4176801318de07fc0428c6880b3004c2b0862d0e3e180c12d885500b205ec41287672b0616cc01f929b0fea442c5bd91ac815b18340098c150bce03740878c8306d218dc0bc8c7d0b1e174463c4061802a004c2b0826f08ae1bb40a1845b05b21cbc0308c77196a102c5ee85952dfa026c65440618286004c306806107fa02b46148cdf03fe0a6466981d70c6d) (q (ReplayFast.packedGroup 6 0x11a025c04b00bf001c0ef800b005206bc0828ba300be31f40f0808318ee0a9c08d969a80bf001c0f0800b000e077c5d18c77050a001c014800b18ee07fc64189eb2d35012e0058007005230540208c7c808f31741798c768073002c0038019002604542268c7e8033002c5d140118246002e00c8007008e104c0058029035e18a443180110072199c01f804b05de319a025c63318a100e60258047002205bc0a18007035e006404188630c52002c2058c270072307c01fc46b0572094a01cc60f0a2a13245028c130d8201ba008c0190252011c005860f000e00a402f8667002209b41168175041a04ac01c963d18d21b6c65c403998de1b6c65f40118cce179c431840b0c1e0104661817519a202a46349481007252dc2c7803f002220ca054ccc302ea334452e860f0526132c05483711971017e00c8007008e012c005860f0052308402f8c23000604ac0ba8c1d184e145c0ce405f8bc215840ff8591184e017cafa806e8177309caf98cd08033011c025800b0c1e001c01481af03ca03645cd80bb003207140b78bb505b625b421d86368033183c0018bad176205bc5da8901001e2e8490386c1003102ee5cd8baf2c7a01045da80af976205d40014047809618b4a64804681530f6c205896b12da481c90788351066207c41087330e621e9c3c180ae808f001c01780070052002c02580a9008e102c0d78b9b175258f414c8365175e163c0e28438808f0f6c2f2840b0c1e04140238bad17362ea400781a905360a341998317084d02a60258007005202a405d802f000e2ed421e80da817700bc5d440a9820a011c0018b9b17522ed45d882ed00822e841fc8bae80c31c8c15c914109ce562c000823a8097001c0f0804b0252002c2058007005206bc0548061017613bc0e282f10c1e32b47e88777069902ee00380a90176130c3028629035e0ae4058958b000208ec07381608177001c014806103fe02ec02540a9800e012c094800b0052000c2b680610bca07fc05d80c5023602a2062c40b05e204a4001856d1956041c64c40bb85e232b2030c04b00c202a6178867480c3012c4f582f11965012e025800703be2ea4030826d01b5018600381df001600a403081ff175e04345d3811b01b5021e05889f680c3001c0f08007005e2ed44f588ac80970784003400b800e00a40d78105001601840258c292c7a334c054810500c2012c0058c29010e02ec5db8007005258f4669860d018a31c40eb9480818b04140438007196a104c3198c5a8177041406280068153071466c408780960414003802900c2002c614963d19a617f41fe8299010e33640eb8eec810f001c01483db061e0414291832b0b46242ca4c8681085101d608280471036000c106860d0bca38b40cc82331a150186082804b19be001c0308cb505da115c6384061820a136463882ef03ca2eda025c00b000e005c0144041815257ca00bc017020a011c0018c2919962edc06f812e802f04142f385e31a0d002e003810503be156c0da81cb020a492a003c00b185e01040058017000e012c009801f034a30f2025cc310816183c61d804b188204447e8834d0eee30f2025cc3b1862004c0308c0f2be622d44b6836900ce30f200bc14d00170104005804b00ea007c63f80130bca005c0d280ff114231f203ac04b001601046418061182a01d400981a5003e31fa03ac01718fa0484af98c7f024a22ca030c9c50025012e091800b808202ec005804b0026018416d89d31182511c0a88e3680c318440038013003e01846478c910d320acc0db4061803e004c2f2880f081206acb1e8ccd01fe188415896270676599403a8c688097002c05d80410026007c03083db0096021c05ec1a5184501860038c1703d60184644404b8bca0f6c0258087802617940f5828f0e0220849078cef01fe32ba025cc210096308a005c0bb0082001c00f80bd0026041464b8cd92c7a334c2fe800b0002130c310820702e2021a05ec041020a30a408281eb196a02f400940bb8082032405d801f0026037466b946d09a9037600f801302ea089c0338c6b05da32ba05dc04101760324003801f002603742f38cd719a23254b1f80fe8193041466f8041003e004c033810519b102ee05d80410026007c6138067184502ee02080bb035a004c070801f002607140a040bb8082001c064801f002603840a080672d6e02ea0a0d61919ad032600f80130c0a03840f58cb3195e4974261862110260a540b892908083010461780c9262104c661c86671861041e28a829081fb30c461d833b05520d32064c041019203f4165840b04da041c2f296b71872145450287b118660bc43608c34822330ec0ff8c30820f27ac62040fd80820532064cb9d00830104988406b8c220682020c10700d606b402081111746032400b8611024603f426680b1190617941ed8c79030a3172088c0410c5a09b4088953903f61b0463a40fd881a005c23d8c7b1906173403cc3db102218440d5896b12da481c0b48079241e20d44198043103e1eb43d3807b8de61e0c36a4041835a01ac064810700d6050403d834f01fa482c4b5837102624cac3d2804101620d3c905896b06e20bbc6324041869e230490786fb020a067c65b8cc90b5e0bc40cb8040826304140a780b1198101ee0a080150ac2041c0358ba500f6133405889f702622ed45d083db0169) (ReplayFast.packedGroup 6 0xe4403c860f0c6e25b445a920f0dfa02e405f815d006601cc0218211216e031c380877d00f6520463384fd22223ea46328517015501ee90790b70efa22d42f386fd001a031c05c815d017e2eb427e8fa910c6124a019c5e70c1e18dc4b688b50dfa02fc1c88007082e00343168bb50cce52046648c6f00660a1c07b87290cd61f2412780b704aa0de203cc01700ce011c02685e700e201cc020820d0006148c2d185fd2932023c970814c80e7001c13683e50ca63bb2038c10519bd0136023807100461b043078073009901d6431845880e70034003862d182613240598c1e80e3019c037c00d184d00ce5c4803280d72ea43ec8ba680d3012c60d4067802e05bc0234041820a18345db948118e100ce01981f4802f003400b8d09000e0104307863712da25dc45a888500ce0f6437e80b92be602fc05d8157008623c489887010b3a31a4923855480cf003400b804100ce3082019c1af082e0a1c1f29247079603a406b8307026609a40194067801a3424307863712da22d41a680ba8083005c0118021008222f44e681050dbe337a030c00d000e306c1f488592c3e304202fcf65183101360068b9a809710041e7800d000e248c0348bdd0f4a0dfc608872f0bad00860828020802f005c0ba8047801a5b12020c26d001a022c08280ad176d008e0068134804301046694017801a000c6818017041a183431b896d116a0084001820d001a02ec0ff8c21175e199c6614021801a041423781ff00e9005e0068d03000e0044307863712d625b490388b500323d9400b83cf0802248c0348bdd0f4a1cbc0108449018100861bf800d000e175c6088c510cce2e7a00bc00d1a060044307863712da22d400b8019801a09b40854017801a340c008860f0c6e25ac9038f65002e30645d386671939005e00895f5001a340c307863712da22d40874011802e00360038011002a003400c8c890042056413b4021808e012c00a800d192a179400c8c89002204a40038003191a13bc28a82f32e26347462f872f0f623124b278c86803300340238015002204a40038019191a01ac64394e309861d1caa28c312a7213ba00cc0070822012c00a800d192a011c30780110a2a173437a896b18be0a1c0109273190e0354618400d80960044094800700be008c0088047001a006402685e5000e017c0ac80610a2e04340ff8067193d0186307863905e625dc0448c6080bf011c00c804d0bca0f3c00680110252001c15f800309de04345208c9d0a2a1734b898d1d12da1eb43d3920f103e01ec410404d80320f3c006804b008e183c0088129194a04341c0820d2c9a000c397955c80470bac1064019802204a40258019041a001c006804d05d6017a00cc00d009a017c00885170096006401181e100c1008e01181ff001a013402f80110a2e011c082953901da019e0588c9a80bf004428a8105033e092c655404d80460f6c2f2804b008e183c0088129000e18e44b6920f103e3f443be804d041a000c02f806708220f9c0f0962b1855019e30281ad195a30d4ae595990c4a00040b681730c5619ec263807280bf000c2f28007081a070c093404d92d6481c01185e5001a011c00382bf020a3d9407281e11866103403c4023801a012c0088129000e32cc011820d05d6000a011c04b00cd0086023840700960044094800704da05643d8804d140900360258047002204a40d680070042008c03785e5001a145402f820d045a01c4a718015038a03f2038c42502520b52030c061016230da02fc011008e0084011806f0bca003428a819b03fe145c1798c65016231a2006c401000e2814065805f0f4a1cbc006406f809600441798c6e80470044094804b0046083400182eb000d008e00880230a2a145c037806b0033012c00c80b1195101be0358caa8047008c035c3e700c9008e010806b008e001c15f8a4918c6098461a8023189901ae0258047000e32cc0f08c41289e3162010c021000d019e0828527026d018600a81111881017e1798c448097001c025824500f9012e0088129000e03c40384047800e04140238c4329c604140238c430cf2041466585e30022000c06f85150c7225dc44280471886005464b80070fb2329c06a82f318e1011e00881290c5a072c0fd8105000e10441f3962b18b500861f881ad066a1d1c14384170da648e41278021014e0ad2008c01100730ce4003402983a2004a00cc015012e3222008c1ad002200645d8800303c22e740148bb5038a04145db8081175e08c47e84029802202bc00cc011003200441f38105176e54e40328ba6803307845ce4011802204145db8ba90102001c0868ba700322e740118b9e803300a45da8ba90bca04145db8039174200645d7856101020f3c035920f28622eb404380b480732ea400c8baf020a2edc040810d174e00e408d8b9c807304145db8081021a2e9c0039209173d00a60148bb1138a000a014cba9003212545d74019820a2edc040810d174e10041e780070bc21644034892317ba0dfc3d2872f0bae2e7a008c0070e8e2ec4aae80028017019c0fe40078052017c0038629001606bc01c8019002203ec15c846b10c6094a01cc029000e18a400581af00320044023806100be002c07d4019800e00bc00c402980be002c0038029020a012c01c81e50032321460a8c7d01f658f40ba8c828073002c01c812904da))) (q (ReplayFast.packedGroup 6 0x26e01d81e7186d025e04b803a8057002404d88550e3e1d7436c86e301362154015913f0f160ec4080409d8086016c0b380708137215404d802b0011026e3c5879302fd0266af992370bd501a60348041000a00240ba80610096016c17982f100f601e4239854b0efa083c05292250fb101a6055804080bf000403440458132027404d809f20c5007e1c88863082e0c1421a401987ce4902000c0010011002e005801f08160072005c40107fa0062000c00b0c0a130c0958625035e0004a1981710bba1ce439f852900da011402f813c8017002400580a9035e02b40e28070815b58f402140a98152016a005c009008205d400540ab810e0082054c093022a113400440a785da01ea02fc4650b11009602c802500de58f402f40a180b658f4038409f813a1224837409d8132026c24f848720c9026e25184a10485026604e8a85094a123c8ea402d81321d341b3802c81331d3404c849708fe419204cd05d091646e200ac0150011025e14b8cc08127001401040918b5a056a047c11b03f90236176807881171a5c08c4003800609aa044c0030381021e00181b88107000ca1b40818006338a03ec003187d01ee0018c6c80f3000c640407380063802038c003199d01be0018e1280d7000c69b406980063852033c0031a5901860018cb080bf000c70c405b8006324a02cc0031bed01360018cd48097000c651404780063372021c003184901060018cda8077000c65e4039800636ca019c00318ad00c60018d96805f000c6a54029800635ca013c0031af500960018cf88047000c6cd402180062eca00fc0031bb900760018e1a8033000c6f74017881a185c21189d311823dcc0e687a5023900562d38ff28013000c0044013875a226a008c29f05420a9483f400f8f62102404d808d019d00360718fe0800f001c0018da4800f000c5fe8bd905da2f8a002c42b00070054002801f0026000c003811719210016002800d002e003c320860f0022000c003862d18be3234a4286db1cca22d4645870112da1d1c8a0955d004e323a00bc00d000a183c00880470006003c64a8c5f02ea51fc28a8c8c8023011c001826d001a001400880730b1e16442ca8081191e322c32085d1191900460018047000e00ec64a400f80060202006c003001a305a002c105192e000e01c8003001a030c00340038022005c002858f000e000c1068595003200740078667196e1bac0108c6705e6399465587010e8e218c3af4021800e008465583e50d8248d4a9f8c9c8043001c096951f0261003e00b8011000a163c001820d0b2a006400e860f000e2eb4480800f174205a4a8f8b9c803b33243338bb48033000c106860f001a2e6c6138c1f183a132428a85cd182625ac90386eb1eca024460c86c11835004600b8005000e004401180710032083400e8105023d006608281d705bd005e00b801902ea004a00cc01707d20014003885902de587c00c802102ea000c62a40218b2200845d7866702ea330a00cc01702de0014006809f02ea000c6114017808e004c3018813001a18b402c4005800e005c00c8005004a204430780310352179c1ec863712d625b445a86fd2be602fc014802f0066101c17e8bdd1aca1cbc13e80ef008500be30785e7005e18da019c1e5186500c600280170066005c00c8005004a00c4307804b080e003461380411835012e307800d19ee33d420080418aee0b5a018c0130c06204c0068155181d00960118031002e004c0828cdf2c7a007c0128cd28063005c00280130c06204c08281551885001600c8017025200140208031025201042068611001a001c60c8143184e18dc5ee94b307b625ac049872f01f20e9460d827d26ad010630881ab000e0afc2f383d9045618dc0b2815f12d625b402680a08063005c0028019001a3064030800d2a72308c00380130062304c1eb86110126012c1338c20800b006400b86110252001c15f81050046179c1ec822b0c6e05940af896d14ee5b9445a94b32556001437e4019802e04a400382bf0032183c02081a90bce0f6431b896b12da22d437e80b92be602fc0b2815f009a00a402d81e50087004c61d8c410bfa56bc021405b800e0afc09481a90bce0f644b5896d116a1bf405c816502be0134017c02f186a135c6204029800e00a400b404da4160262020c017009a0104019c00d0065010602680410032001c307800d072257fc4b581430c6d01360208019001a050c0344041802e004c00680411842007c05e404b834a004a020c019001a178402595f5183500ce0f28c0e8033005c00c8013020a007c01240198046006400b4025834a336200cc007004204146698cd9045e27cc6214017802e019c01980250c1e01042f3863712d625b490388b5009a016c039805f041a00642fe832a80bf04147b280f3290a2e9a02dc60f0bce18dc4b59207176a3294a408f6504da31ba026c60f0bce18dc4b68977110a25ac903800d020a01ac02688f10b16044c072826c809b32cc65283810b150106012860f002e019c006806f0bca0f6c31b896d116a483c40f877d0082083400c85230bfa168cacc8c0700b605dc0d881c48083019c019802500de1794307863712d6481c006805e804b005c033800d008e008c2f3807100e6010410680030a46168c2fe808f12da18dc3088025029900ce0338017001a011c02685e707b2) (q (ReplayFast.packedGroup 6 0x1e0008009000e5adc0fb400780c20224002833900410006019800b002a003400095830fde3a0c011400180220014010800700d21bb40ef804300161c043ab8e71003a02fc0004011800a00840038069001a1bb400a839903be010c3b087010022008a006c00500421bb40ef804303ca00340038069003e1d843808d430031007e00280210dda00541cc81e5000e525400f81090071007e002802103ca003400c80050042001c03481df0086481c1734001822a00041a085b2803b001401085810ece00543ce8007292a02ac1cc88030412192c042872c8017001401081e5000a00840068045000e002c0258f650002013200cc00700e600747b2805e8017001c0348019003e009c02183e1001a5254005837f13b222142148060803f0e6400a4019800a008400394950032007c014802d012a05141264029803e00640028021002a0794139821900c2008ea4a8088803f007c0008030803f0014010800700d2009c021801503ca0034a4a802900463d944e98567003d00663768032802b0054002802103ca52540308079001200dc0534015800a008400a81e5000e006403080010075006642481030d3e560a00ac005004200541378008802b525400c801e800b001403e8019002a0182002c00d06f6011c002805b000600ac02081cb001204a403a804b005e22cc4e08fd100e217f418d805d008500be0158041000a016c1ed920b074a38dc98a827d01f202bc03c402b839600240948330802b04a400a9674801f16cc17b4007801e143c001800929c600ac0178006806b01b4124804e805f0214007402b801e00ac010800900aa0a242fe872301c609bc273857f046a0e4c10b80f4805704a4047800e80330004001400f801e00bc02180a10055003e0078019005f0784017402b806a04a4052802a806b00840248040805f077c015c09300b60184017802b008100be03880212c7a002402182f32d6e01ea013c1df03c2078c0568020803f00bc013401983ee024c0b1800880271bb403283b507660ebc43186c10056103c06987cb0c42560c1bb94f9101216042bd872d267e13ac0a280168023147409f400f83ca024a001c0a9009a00d4007804b000654e403e4003815200d4026800f00963d944e9920f116a002400184d9008207840f280431a461c0402183e10be6002404981bd037602fc75c809c801f1b04001c0a9009a002403d800303d6021c0f280430102010403e83dd0be6185401a8011081e007c1c8807910c6019444f83af00b64bac01e800e802302a401a800303ca01f402695390095003e187827f081a203c2f983dd001e0604aed8053065a2304008920f11c61c0418b8822801f15a41bb8147019a022c2674003800602a400488630162003c03e8629007d003e02681cb03ea218c0e58459009601ec0b7804107be00d4408806300b60bf44ea800f06fe006403c4003815201ec0268071016607841f3807d006a20bc431962f0106000c01a840d004202d429080d1002615e205ac2ef00f102ce0548009016a02cc03c40b585de0082054c0090bee07bc30d8865046e1a9c0f880b503d202a435e8008816b02d400440b197aa0f02006c82f001a00d43458008806b003401a807b250a55f403c82ed00c100d600680b104ae00245a78041101e515c026807d00f2542c1d683b9082a106c030804b006a016c9c080928163543400640a38b6209d2006c0a3196a01145db800d18860024a7187aa808b003462181e7008d003605180470012072c0228c71001a5adc0f94045814632d409c80a3196a01141768c84808b011c02280088147002402386bd008e002464280b1176e028c05ac5f710ce0e1c30d87232c763f8495c8697094e03a429c9414816307c402340a9815245a2057c74726ad02b6a4a969f189902a699286ae814b00240ba8040801b1c8c00640138b26004a04fc4910025026e2458012812f122400940918946004a046c39b05390226046807a805f022401740118526069c008406383d6024a024c1e7010d011630d80ea8077011c026805b021a012a016c4b7008a004a00bc4b3005a004a00ac009002a538c03c401580420bc40304013813632a401d81e90026322c0548bab013e307400a95f31972002401d886702ea32fc73e9131017e319439193e9046d004e0548017002a00ec009885f013e30740048cb91756243479c8c648027005c65f809f183a005473e80bf001232e45d58f3918ca1a0c3918012802f30dc00b80490b6e32fc00b8c3700920e2418083e3002a027c60e89fd02ba56dc1d1814b1981012601d809f183a214c02483a319810126031803a802f005401d809f183a005c0ae89fd0092018e42f8cbe8093027c60e8015002e05744fe85b7197d005e61b803b0bea012400b8cc101221e742d680628123326c01d885f2a72029200bc049186e00ec04f8c1d0a061e7c65f80171981012601d839701210056459920b002a0124056803b013e30740048cbb197e44f464d823f012d02b601d81e9186d0126459920b007607a461b803b0092330471b80f9007645a400440158076219400a803a815307c401d40a583e2083204fc03b03de32a404dc09b1982027c63c82ed0276319204fc03b0862330404dc09f18ca0bcc04d409f8076313c43086ed2c76002204dcbab0056026c01d81ed197e307401d823f0011) (ReplayFast.packedGroup 4 0x3400080150011000600080070011000600280170012000c03b80008007003c9d28003000b0024002800f0016006c0288018801700440078012800f001c0054013adfe015c00587550025006e00f801b003a026c839401fa3e6476c04f906c803b025c00dd1e70122419a00cc349000345a400040159fe60002009cfe1000100462d68000801f16c4000400d90c20002005c5ab0001001e000861b014614e42fb875525724dd47f040058c8e0002001c00924ea00060198001084a001a000c00700060e640058069001a1bb4002802103d601fc1f184ad10c61aec02182090eca16041db872f0d6e200c19f861f02ba27f445a89d31182000404180472bb6019cae7806a8007002c034800d0e021bb40028021000e0e6c43181eb00860f842f9800f100620243be88231396220c4fe809d0b46000a007c6ed10c61d9400686c5001e01b4004400f8f7a000a005c011001601841c9800d0dda1b0401a8008801700440058393001a1c0437680050042000405586630512005400c840f0d82004c2b4800f003654940464019808600140558cb300de026402c4015800a02ac431802480230044005800107c607da008c06500c1002e002800b00410036ac18863000207dc0028021051e0022005c1eb00c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41231 : (runProg 6 (evenMask 217) (s41231,get4 s41231 0) p41231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h80 h88 h99 h103 h104 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3099 124),(R (R Z6626 u64 64) u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4016,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z4858,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z5658,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3333,Z6949,(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),(R Z4126 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1820,(R (R Z4974 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2524 49),Z6045,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z321,Z3591,(R Z7247 u64 64),Z321⟩,⟨(R u93 Z1281 93),Z4336,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2019 103),Z5156,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,Z6220,Z2734,Z2734⟩⟩,⟨⟨Z512,Z3773,Z7555,Z512⟩,⟨Z1414,Z4668,Z1414,Z1414⟩,⟨Z2234,(R Z5373 u20 20),Z2234,Z2234⟩,⟨Z2953,Z6442,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3182 u64 64),Z6666,(R u65 Z24 65)⟩,⟨Z924,(R (R Z4055 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 Z1595 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5768,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z186,Z3390,(R Z7009 u104 104),Z186⟩,⟨(R u24 Z1108 24),Z4183,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1836,(R (R Z4996 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2556 113),Z6080,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3642,(R Z7352 u64 64),(R u103 Z344 103)⟩,⟨Z1328,Z4420,Z1328,Z1328⟩,⟨(R u45 Z2084 45),Z5212,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2775 120),Z6278,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z561 u76 76),Z3842,(R Z7696 u64 64),(R Z561 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z4736 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2270,Z5421,Z2270,Z2270⟩,⟨Z2992,Z6526,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,Z6713,(R u1 Z41 1)⟩,⟨Z967,(R (R Z4073 u12 12) u76 76),Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4935 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2471 80),Z5966,(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨Z255,Z3462,Z7093,Z255⟩,⟨(R u24 Z1149 24),Z4228,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1894 u39 39),(R (R Z5020 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2603 113),Z6128,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z3707,Z7515,Z380⟩,⟨Z1357,Z4548,Z1357,Z1357⟩,⟨Z2157,(R Z5315 u20 20),Z2157,Z2157⟩,⟨(R u120 Z2820 120),(R Z6370 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u80 Z708 80),Z3873,(R Z7743 u104 104),(R u80 Z708 80)⟩,⟨(R u93 Z1494 93),Z4770,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5476,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3030 124),Z6560,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z88,(R u124 (R u120 Z3307 120) 124),(R (R Z6848 u99 99) u104 104),Z88⟩,⟨Z1019,(R (R Z4095 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1755,(R (R Z4954 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z6010,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3506,Z7175,Z288⟩,⟨Z1193,(R Z4274 u20 20),Z1193,Z1193⟩,⟨Z1946,Z5058,Z1946,Z1946⟩,⟨(R u124 Z2663 124),Z6178,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z466,Z3737,(R Z7536 u99 99),Z466⟩,⟨Z1386,Z4596,Z1386,Z1386⟩,⟨Z2189,(R Z5342 u20 20),Z2189,Z2189⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6406,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z806 80),Z3979,(R Z7782 u99 99),(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),Z4819,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z5541,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3083 124),(R Z6590 u99 99),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3103 124),Z6634,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4028,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z4887,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2381,Z5701,Z2381,Z2381⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3351,Z6953,(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1076 93),Z4136,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z4980 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u49 Z2528 49),Z6050,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3614,(R (R Z7271 u64 64) u104 104),(R Z325 u39 39)⟩,⟨(R u93 Z1293 93),Z4366,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5176,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2752,Z6238,Z2752,Z2752⟩⟩,⟨⟨(R Z533 u12 12),Z3795,(R Z7587 u64 64),(R Z533 u12 12)⟩,⟨Z1440,Z4676,Z1440,Z1440⟩,⟨(R Z2239 u99 99),(R Z5380 u20 20),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2970 u60 60),(R Z6498 u99 99),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3207,Z6678,(R u65 Z28 65)⟩,⟨Z929,(R (R (R Z4060 u12 12) u20 20) u76 76),Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4920 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5788,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z191 u76 76),Z3422,Z7054,(R Z191 u76 76)⟩,⟨Z1120,(R Z4190 u20 20),Z1120,Z1120⟩,⟨Z1859,(R (R Z5002 u12 12) u76 76),Z1859,Z1859⟩,⟨Z2575,Z6088,Z2575,Z2575⟩⟩,⟨⟨Z353,Z3649,(R Z7492 u99 99),Z353⟩,⟨Z1335,Z4474,Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z5225,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2779,(R Z6292 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3848,(R Z7705 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z4740 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2276 124),Z5433,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3012,(R Z6534 u99 99),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R u120 Z3295 120) 124),Z6741,(R u1 Z45 1)⟩,⟨Z971,(R (R Z4077 u12 12) u76 76),Z971,Z971⟩,⟨Z1729,(R (R (R Z4939 u12 12) u20 20) u76 76),Z1729,Z1729⟩,⟨(R Z2482 u104 104),Z5980,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z267,Z3467,(R Z7106 u64 64),Z267⟩,⟨(R u24 Z1154 24),Z4247,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5027 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),(R Z6136 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3715,(R Z7521 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1362,Z4556,Z1362,Z1362⟩,⟨Z2171,(R Z5321 u20 20),Z2171,Z2171⟩,⟨(R u103 Z2827 103),Z6377,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z722,Z3877,Z7748,Z722⟩,⟨(R u93 Z1498 93),Z4783,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z5508,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3034 124),(R Z6567 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3317,(R Z6856 u104 104),(R u1 Z92 1)⟩,⟨Z1029,(R (R Z4101 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1759,(R (R Z4959 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u113 Z2511 113),Z6018,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z292,Z3547,Z7202,Z292⟩,⟨(R Z1198 u88 88),(R Z4292 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1950,Z5093,Z1950,Z1950⟩,⟨(R u124 Z2669 124),Z6190,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z483 u12 12),Z3756,(R Z7540 u104 104),(R Z483 u12 12)⟩,⟨Z1395,Z4603,Z1395,Z1395⟩,⟨Z2198,(R Z5350 u20 20),Z2198,Z2198⟩,⟨Z2893,(R Z6414 u99 99),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z813 80),(R Z3986 u20 20),(R (R Z7795 u64 64) u99 99),(R u80 Z813 80)⟩,⟨(R u93 Z1530 93),Z4826,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z5558,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3087 124),(R (R Z6598 u64 64) u99 99),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u45 (R u29 Z3121 29) 45),Z6648,(R u1 Z15 1)⟩,⟨(R Z904 u20 20),Z4044,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2386 45),Z5723,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3359,Z6987,(R (R Z166 u12 12) u20 20)⟩,⟨Z1091,Z4149,Z1091,Z1091⟩,⟨Z1828,(R (R Z4985 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z6064,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3619,(R Z7311 u99 99),(R u103 Z333 103)⟩,⟨Z1310,Z4384,Z1310,Z1310⟩,⟨Z2041,Z5192,Z2041,Z2041⟩,⟨(R u120 Z2763 120),Z6252,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z551,Z3813,(R Z7598 u99 99),Z551⟩,⟨(R u124 Z1446 124),Z4702,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2243,(R Z5389 u20 20),Z2243,Z2243⟩,⟨Z2982,Z6510,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3233 u64 64),(R Z6688 u64 64),(R u65 Z32 65)⟩,⟨Z933,(R (R Z4065 u12 12) u76 76),Z933,Z933⟩,⟨(R u80 Z1648 80),(R (R Z4924 u12 12) u76 76),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2446,Z5852,Z2446,Z2446⟩⟩,⟨⟨(R u1 Z201 1),Z3430,Z7084,(R u1 Z201 1)⟩,⟨Z1140,Z4200,Z1140,Z1140⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5007 u12 12) u76 76),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u49 Z2579 49),(R Z6100 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3665,Z7496,(R u24 Z359 24)⟩,⟨Z1347,Z4494,Z1347,Z1347⟩,⟨Z2136,Z5275,Z2136,Z2136⟩,⟨Z2802,Z6360,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3853,Z7730,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z4745 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2285 124),Z5454,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3018,Z6542,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z3299 120),(R Z6798 u104 104),(R u65 Z65 65)⟩,⟨Z982,(R (R Z4082 u12 12) u76 76),Z982,Z982⟩,⟨Z1735,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2496 49),(R Z5994 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z3493,(R Z7136 u64 64),Z276⟩,⟨Z1161,Z4252,Z1161,Z1161⟩,⟨Z1927,(R (R Z5040 u12 12) u76 76),Z1927,Z1927⟩,⟨(R (R Z2651 u20 20) u56 56),Z6148,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z3724,Z7525,(R u1 Z420 1)⟩,⟨Z1368,Z4567,Z1368,Z1368⟩,⟨Z2180,(R Z5328 u20 20),Z2180,Z2180⟩,⟨Z2831,Z6382,Z2831,Z2831⟩⟩,⟨⟨Z750,Z3881,(R Z7758 u64 64),Z750⟩,⟨(R u29 Z1502 29),(R Z4790 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5526,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3042,(R Z6574 u99 99),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3321,(R Z6868 u64 64),(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),(R (R Z4114 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1763,(R (R Z4965 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R Z6026 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3566,Z7209,Z296⟩,⟨(R u24 Z1209 24),(R Z4312 u20 20),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1968,Z5114,Z1968,Z1968⟩,⟨(R u124 Z2674 124),(R Z6198 u99 99),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z502,Z3761,(R Z7544 u104 104),Z502⟩,⟨Z1406,Z4616,Z1406,Z1406⟩,⟨Z2206,(R Z5357 u20 20),Z2206,Z2206⟩,⟨(R u113 Z2921 113),Z6424,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z823 80),Z3992,(R (R Z7802 u64 64) u104 104),(R u80 Z823 80)⟩,⟨(R u93 Z1534 93),Z4839,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z5586,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3091 124),(R Z6604 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),Z6658,(R u65 Z20 65)⟩,⟨Z920,(R (R Z4050 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1591 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z5745,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z177,Z3382,(R Z7000 u64 64),Z177⟩,⟨(R u24 Z1099 24),Z4156,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1832,(R (R Z4991 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6072 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3635,Z7317,Z340⟩,⟨Z1321,Z4402,Z1321,Z1321⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5198 u20 20),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2771 120),(R Z6264 u104 104),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z557,Z3823,(R (R Z7611 u64 64) u104 104),Z557⟩,⟨(R u124 Z1454 124),Z4732,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z5407 u20 20),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z2986 124),Z6518,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3258,(R Z6706 u64 64),(R u1 Z37 1)⟩,⟨(R Z958 u20 20),(R (R Z4069 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4928 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5956,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3455,Z7088,(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),Z4215,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),(R (R Z5014 u12 12) u76 76),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2589 49),Z6114,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z3679,(R Z7500 u64 64),Z366⟩,⟨Z1353,Z4527,Z1353,Z1353⟩,⟨Z2150,Z5301,Z2150,Z2150⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6366 u99 99),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z693 u16 16),Z3857,(R Z7735 u99 99),(R Z693 u16 16)⟩,⟨(R u93 Z1490 93),Z4754,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z5468,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3024 u60 60),Z6550,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3303 124),(R Z6840 u104 104),(R u65 Z69 65)⟩,⟨Z986,(R (R Z4087 u12 12) u76 76),Z986,Z986⟩,⟨Z1751,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1751,Z1751⟩,⟨(R u49 Z2500 49),Z6002,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z284,Z3500,(R Z7145 u104 104),Z284⟩,⟨Z1187,(R Z4262 u20 20),Z1187,Z1187⟩,⟨Z1937,(R (R Z5046 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6164,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3730,(R Z7532 u99 99),(R u65 Z447 65)⟩,⟨Z1380,Z4587,Z1380,Z1380⟩,⟨Z2185,(R Z5338 u20 20),Z2185,Z2185⟩,⟨(R u120 Z2871 120),Z6392,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u80 Z758 80),Z3886,(R (R Z7774 u99 99) u104 104),(R u80 Z758 80)⟩,⟨(R u29 Z1506 29),Z4808,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z5533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3079 124),(R Z6582 u99 99),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3326,Z6903,(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),(R (R Z4118 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1789,(R (R Z4969 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6034,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z300,Z3582,Z7224,Z300⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z4328,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R Z1973 u104 104),Z5143,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2708 113),Z6210,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3765,(R Z7551 u64 64),(R Z507 u76 76)⟩,⟨Z1410,Z4651,Z1410,Z1410⟩,⟨Z2212,(R Z5364 u20 20),Z2212,Z2212⟩,⟨(R u113 Z2939 113),Z6432,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z827 80),Z4008,(R Z7829 u64 64),(R u80 Z827 80)⟩,⟨Z1553,Z4850,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5608,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3095 124),(R Z6612 u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3100 124),(R (R Z6628 u64 64) u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4023,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z4859,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5665,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z139 u99 99),Z3337,(R Z6950 u99 99),(R Z139 u99 99)⟩,⟨(R u29 Z1057 29),(R Z4128 u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,(R (R Z4977 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z6046,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3595,(R Z7248 u99 99),(R Z322 u39 39)⟩,⟨(R u93 Z1286 93),Z4342,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2023 103),Z5158,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2742,Z6224,Z2742,Z2742⟩⟩,⟨⟨Z525,Z3774,(R Z7556 u64 64),Z525⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z4671,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2236 u99 99),(R Z5375 u20 20),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2964,Z6444,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3183,Z6668,(R u65 Z25 65)⟩,⟨Z925,(R (R Z4056 u12 12) u76 76),Z925,Z925⟩,⟨Z1604,(R (R Z4915 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u109 Z2420 109),Z5772,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3395,(R Z7021 u64 64),(R Z188 u76 76)⟩,⟨(R u24 Z1109 24),Z4184,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1837,(R (R Z4997 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6082,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3644,(R (R Z7376 u64 64) u104 104),(R u103 Z345 103)⟩,⟨Z1329,Z4422,Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z5213,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2776 120),Z6280,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z562 u76 76),Z3843,(R (R Z7697 u99 99) u104 104),(R Z562 u76 76)⟩,⟨(R u29 Z1472 29),(R (R Z4737 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2271 124),Z5422,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2997,Z6528,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3291 124),(R Z6723 u104 104),(R u1 Z42 1)⟩,⟨Z968,(R (R Z4074 u12 12) u76 76),Z968,Z968⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4936 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),Z5974,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z261,Z3463,(R Z7094 u64 64),Z261⟩,⟨(R u24 Z1151 24),Z4231,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5022 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2605 113),Z6130,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3708,Z7516,(R u80 Z381 80)⟩,⟨Z1358,Z4552,Z1358,Z1358⟩,⟨Z2158,(R Z5316 u20 20),Z2158,Z2158⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6371 u104 104),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u80 Z710 80),Z3874,(R Z7745 u104 104),(R u80 Z710 80)⟩,⟨(R u93 Z1495 93),Z4771,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z5480,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3031 124),Z6564,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 (R u120 Z3308 120) 124),(R Z6849 u99 99),(R u1 Z89 1)⟩,⟨Z1023,(R (R Z4096 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1756,(R (R Z4955 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6012,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3525,Z7177,Z289⟩,⟨(R Z1195 u88 88),(R Z4276 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1947,Z5068,Z1947,Z1947⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6180,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z469,Z3738,(R Z7537 u99 99),Z469⟩,⟨Z1388,Z4599,Z1388,Z1388⟩,⟨Z2192,(R Z5343 u20 20),Z2192,Z2192⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6408,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z807 80),Z3980,(R Z7783 u99 99),(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),Z4821,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z5542,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3084 124),(R Z6592 u99 99),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3104 124),Z6636,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4030,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z4888,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z5710,Z2382,Z2382⟩⟩,⟨⟨(R Z163 u12 12),Z3352,Z6957,(R Z163 u12 12)⟩,⟨(R u93 Z1077 93),Z4140,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R (R Z4981 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z6058,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z329,Z3615,(R Z7277 u64 64),Z329⟩,⟨(R u93 Z1299 93),Z4368,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5177,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2754,Z6240,Z2754,Z2754⟩⟩,⟨⟨(R Z536 u12 12),Z3797,(R Z7589 u104 104),(R Z536 u12 12)⟩,⟨Z1441,Z4687,Z1441,Z1441⟩,⟨(R Z2240 u99 99),(R Z5381 u20 20),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u124 Z2973 124),(R Z6500 u99 99),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3208,Z6680,(R u65 Z29 65)⟩,⟨Z930,(R (R Z4062 u12 12) u76 76),Z930,Z930⟩,⟨(R u80 Z1638 80),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2424 109),Z5800,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z192 u76 76),Z3424,Z7057,(R Z192 u76 76)⟩,⟨Z1127,Z4195,Z1127,Z1127⟩,⟨Z1860,(R (R Z5003 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2576 49),Z6090,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z3651,(R Z7493 u104 104),Z354⟩,⟨Z1341,Z4476,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5234,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2780,Z6350,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3849,(R (R Z7711 u64 64) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z4741 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2279,Z5434,Z2279,Z2279⟩,⟨Z3015,(R Z6536 u99 99),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3296 124),Z6754,(R u65 Z62 65)⟩,⟨Z972,(R (R Z4078 u12 12) u76 76),Z972,Z972⟩,⟨Z1730,(R (R (R Z4940 u12 12) u20 20) u76 76),Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z5988,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z269,Z3488,(R Z7120 u104 104),Z269⟩,⟨(R u24 Z1155 24),Z4248,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5028 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2626 u99 99),(R Z6138 u104 104),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z406,Z3716,(R Z7522 u99 99),Z406⟩,⟨Z1363,Z4563,Z1363,Z1363⟩,⟨Z2176,(R Z5322 u20 20),Z2176,Z2176⟩,⟨Z2828,Z6378,Z2828,Z2828⟩⟩,⟨⟨Z724,Z3878,Z7751,Z724⟩,⟨(R u93 Z1499 93),(R Z4784 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z5510,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3035 124),(R Z6568 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3318,(R Z6857 u104 104),(R u1 Z99 1)⟩,⟨Z1030,(R (R Z4102 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1760,(R (R Z4960 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u113 Z2512 113),Z6020,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z293,Z3555,Z7204,Z293⟩,⟨(R Z1199 u88 88),(R Z4294 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,Z5100,Z1956,Z1956⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6192,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z491,Z3758,(R Z7541 u104 104),Z491⟩,⟨Z1396,Z4604,Z1396,Z1396⟩,⟨Z2199,(R Z5351 u20 20),Z2199,Z2199⟩,⟨(R u49 Z2895 49),(R Z6416 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z817 80),(R Z3988 u20 20),(R Z7797 u104 104),(R u80 Z817 80)⟩,⟨(R u93 Z1531 93),Z4827,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z5575,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3088 124),(R (R Z6599 u64 64) u99 99),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 (R u93 Z3141 93) 109),(R Z6652 u64 64),(R u1 Z16 1)⟩,⟨(R Z905 u20 20),Z4046,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2394 45),Z5733,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3373,(R Z6991 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨Z1095,Z4151,Z1095,Z1095⟩,⟨Z1829,(R (R Z4986 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2549 113),(R Z6066 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z3620,(R Z7312 u104 104),Z334⟩,⟨Z1311,Z4386,Z1311,Z1311⟩,⟨Z2043,(R Z5193 u20 20),Z2043,Z2043⟩,⟨(R u120 Z2764 120),Z6256,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z554,Z3816,(R Z7599 u99 99),Z554⟩,⟨(R u124 Z1448 124),Z4707,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2244,(R Z5397 u20 20),Z2244,Z2244⟩,⟨(R u124 Z2983 124),Z6512,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3234 u64 64),Z6694,(R u65 Z34 65)⟩,⟨Z934,(R (R Z4066 u12 12) u76 76),Z934,Z934⟩,⟨(R u80 Z1651 80),(R (R Z4925 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2456 u64 64),Z5930,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3451,Z7085,(R u1 Z206 1)⟩,⟨(R Z1142 u88 88),Z4206,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5010 u12 12) u76 76),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u49 Z2586 49),Z6104,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z360,Z3668,Z7497,Z360⟩,⟨Z1348,Z4510,Z1348,Z1348⟩,⟨Z2139,Z5283,Z2139,Z2139⟩,⟨Z2805,Z6362,Z2805,Z2805⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3854,(R Z7731 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z4746 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2290 u76 76),Z5459,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3021 u60 60),Z6544,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3300,(R Z6817 u64 64),(R u65 Z66 65)⟩,⟨Z983,(R (R Z4083 u12 12) u76 76),Z983,Z983⟩,⟨Z1736,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R Z5996 u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z277,Z3495,(R Z7138 u99 99),Z277⟩,⟨Z1164,(R Z4254 u20 20),Z1164,Z1164⟩,⟨Z1931,(R (R Z5041 u12 12) u76 76),Z1931,Z1931⟩,⟨(R (R Z2652 u20 20) u60 60),Z6150,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3725,Z7529,(R u65 Z434 65)⟩,⟨Z1369,Z4568,Z1369,Z1369⟩,⟨Z2182,(R Z5329 u20 20),Z2182,Z2182⟩,⟨(R u103 Z2833 103),Z6384,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3882,(R (R Z7769 u99 99) u104 104),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z4799,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z5527,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,(R Z6576 u99 99),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3323,(R Z6873 u64 64),(R u1 Z103 1)⟩,⟨(R Z1037 u88 88),(R (R Z4115 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1786 u39 39),(R (R Z4966 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),(R Z6028 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z297,Z3572,Z7213,Z297⟩,⟨(R u24 Z1215 24),Z4316,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1969,Z5126,Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R Z6200 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z503,Z3762,(R (R Z7545 u64 64) u104 104),Z503⟩,⟨Z1407,Z4618,Z1407,Z1407⟩,⟨Z2209,(R Z5358 u20 20),Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6426,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3996,(R (R Z7807 u64 64) u104 104),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1535 93),Z4842,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z5588,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3092 124),(R Z6606 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z6660,(R u65 Z21 65)⟩,⟨Z921,(R (R Z4051 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1592 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5746,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z179,Z3384,(R Z7002 u99 99),Z179⟩,⟨Z1105,Z4163,Z1105,Z1105⟩,⟨Z1833,(R (R Z4992 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6074,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3637,Z7318,(R u103 Z341 103)⟩,⟨Z1322,Z4414,Z1322,Z1322⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z5202 u20 20),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 Z2772 120),Z6270,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z558,Z3824,(R Z7617 u64 64),Z558⟩,⟨(R u124 Z1457 124),(R (R Z4733 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5411 u20 20),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z2987 124),Z6520,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3259,(R Z6708 u64 64),(R u1 Z38 1)⟩,⟨(R Z959 u20 20),(R (R Z4070 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4930 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5958,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3456,Z7089,(R u65 Z232 65)⟩,⟨Z1146,Z4216,Z1146,Z1146⟩,⟨Z1871,(R (R Z5015 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z6115,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3689,Z7512,(R u24 Z369 24)⟩,⟨Z1354,Z4531,Z1354,Z1354⟩,⟨Z2151,Z5302,Z2151,Z2151⟩,⟨(R u120 Z2817 120),(R Z6367 u99 99),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z694 u16 16),Z3861,(R (R Z7740 u64 64) u99 99),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),Z4757,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5471,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3026 124),Z6552,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 Z3304 120),Z6841,(R u65 Z70 65)⟩,⟨Z988,(R (R Z4088 u12 12) u76 76),Z988,Z988⟩,⟨Z1752,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1752,Z1752⟩,⟨(R u49 Z2502 49),Z6004,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,Z3501,(R (R Z7151 u64 64) u104 104),Z285⟩,⟨Z1190,(R Z4266 u20 20),Z1190,Z1190⟩,⟨Z1940,(R (R Z5049 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u120 Z2660 120),(R Z6168 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z455,Z3732,(R Z7533 u99 99),Z455⟩,⟨Z1381,Z4588,Z1381,Z1381⟩,⟨Z2186,(R Z5339 u20 20),Z2186,Z2186⟩,⟨(R u120 Z2877 120),Z6396,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z3974 u12 12) u76 76),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u80 Z759 80)⟩,⟨(R u29 Z1507 29),Z4812,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5535,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3080 124),(R Z6584 u99 99),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3327,Z6918,(R u65 Z117 65)⟩,⟨(R Z1041 u88 88),(R (R Z4119 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1791 u39 39),(R (R Z4970 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z302,Z3585,Z7225,Z302⟩,⟨Z1254,Z4330,Z1254,Z1254⟩,⟨(R Z1974 u104 104),Z5146,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2713 113),Z6212,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3767,Z7552,(R Z508 u76 76)⟩,⟨Z1411,Z4652,Z1411,Z1411⟩,⟨Z2219,(R Z5368 u20 20),Z2219,Z2219⟩,⟨Z2942,Z6434,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4012,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1554 29),Z4852,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z5611,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3096 124),(R Z6616 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3101 124),Z6630,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4024,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z4870,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2364 109),Z5666,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z141,Z3339,(R Z6951 u104 104),Z141⟩,⟨Z1065,Z4130,Z1065,Z1065⟩,⟨Z1822,(R (R Z4978 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2526 49),Z6047,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3596,(R Z7249 u104 104),(R Z323 u39 39)⟩,⟨(R u93 Z1287 93),Z4362,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5163,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2743,Z6228,Z2743,Z2743⟩⟩,⟨⟨Z530,Z3793,Z7585,Z530⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z4672,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R Z2237 u99 99),(R Z5376 u20 20),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2965,(R Z6448 u64 64),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3205,(R Z6672 u64 64),(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z4058 u12 12) u20 20) u76 76),Z926,Z926⟩,⟨Z1606,(R (R Z4916 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2421 109),Z5773,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z189 u76 76),Z3413,Z7039,(R Z189 u76 76)⟩,⟨(R u24 Z1111 24),Z4186,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1838,(R (R Z5000 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6084,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3645,Z7490,(R u103 Z346 103)⟩,⟨Z1330,Z4430,Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z5216,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2777,Z6284,Z2777,Z2777⟩⟩,⟨⟨(R Z563 u76 76),Z3845,(R Z7699 u99 99),(R Z563 u76 76)⟩,⟨(R u29 Z1475 29),(R (R Z4738 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2273,Z5426,Z2273,Z2273⟩,⟨Z2999,(R Z6530 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z3292 120),Z6724,(R u1 Z43 1)⟩,⟨Z969,(R (R Z4075 u12 12) u76 76),Z969,Z969⟩,⟨Z1712,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1712,Z1712⟩,⟨(R u80 Z2477 80),Z5976,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z262,Z3464,Z7096,Z262⟩,⟨(R u24 Z1152 24),Z4232,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1905 109),(R (R Z5023 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z6132,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3710,Z7517,(R u80 Z384 80)⟩,⟨Z1359,Z4553,Z1359,Z1359⟩,⟨Z2159,(R Z5317 u20 20),Z2159,Z2159⟩,⟨(R u120 Z2822 120),(R Z6372 u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u80 Z711 80),Z3875,(R Z7746 u104 104),(R u80 Z711 80)⟩,⟨(R u93 Z1496 93),Z4777,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z5493,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3032 124),(R Z6565 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3309 124),(R Z6850 u99 99),(R u1 Z90 1)⟩,⟨Z1024,(R (R Z4098 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1757,(R (R Z4956 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u113 Z2509 113),Z6014,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3531,Z7185,Z290⟩,⟨(R Z1196 u88 88),(R Z4280 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1948,Z5071,Z1948,Z1948⟩,⟨(R u120 Z2667 120),Z6182,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z476,Z3739,(R (R Z7538 u64 64) u99 99),Z476⟩,⟨Z1391,Z4600,Z1391,Z1391⟩,⟨Z2193,(R Z5345 u20 20),Z2193,Z2193⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6410,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z811 80),Z3983,(R Z7785 u99 99),(R u80 Z811 80)⟩,⟨(R u93 Z1528 93),Z4824,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z5549,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3085 124),(R Z6596 u99 99),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3105,Z6638,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4042,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z4903,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z5711,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3355,(R Z6958 u64 64),(R Z164 u20 20)⟩,⟨(R u93 Z1082 93),Z4144,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,(R (R Z4982 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2530 49),Z6060,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3616,Z7307,(R u103 Z330 103)⟩,⟨Z1304,Z4374,Z1304,Z1304⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5181,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R Z2757 u56 56),Z6244,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z537 u12 12),Z3799,Z7590,(R Z537 u12 12)⟩,⟨(R u124 Z1443 124),Z4691,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2241 u99 99),(R Z5383 u20 20),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z2975 124),(R Z6504 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3209,Z6682,(R u65 Z30 65)⟩,⟨Z931,(R (R Z4063 u12 12) u76 76),Z931,Z931⟩,⟨(R u80 Z1642 80),(R (R Z4922 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2435,Z5801,Z2435,Z2435⟩⟩,⟨⟨(R Z193 u76 76),Z3427,(R Z7067 u64 64),(R Z193 u76 76)⟩,⟨Z1128,Z4196,Z1128,Z1128⟩,⟨Z1864,(R (R Z5005 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2577 49),Z6092,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3661,Z7494,(R u24 Z356 24)⟩,⟨Z1344,Z4478,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z5253,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,Z6352,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3850,(R Z7717 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z4742 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2280 124),Z5442,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3016,(R Z6538 u104 104),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3297 124),(R Z6755 u99 99),(R u65 Z63 65)⟩,⟨Z979,(R (R Z4079 u12 12) u76 76),Z979,Z979⟩,⟨Z1733,(R (R (R Z4941 u12 12) u20 20) u76 76),Z1733,Z1733⟩,⟨(R u49 Z2492 49),Z5990,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z270,Z3489,(R Z7127 u64 64),Z270⟩,⟨(R u24 Z1156 24),Z4250,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1924,(R (R Z5036 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2628,(R Z6140 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3718,(R Z7523 u104 104),(R u1 Z408 1)⟩,⟨Z1364,Z4564,Z1364,Z1364⟩,⟨Z2177,(R Z5326 u20 20),Z2177,Z2177⟩,⟨(R u103 Z2829 103),Z6379,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3879,Z7752,(R Z747 u16 16)⟩,⟨Z1500,(R Z4788 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z5521,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3037,(R (R Z6570 u99 99) u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3319,(R (R Z6862 u64 64) u104 104),(R u1 Z100 1)⟩,⟨Z1031,(R (R Z4103 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1761,(R (R Z4961 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z6022,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z3559,(R Z7206 u99 99),Z294⟩,⟨(R u24 Z1203 24),(R Z4306 u20 20),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1957,Z5101,Z1957,Z1957⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6194,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z492,Z3759,(R Z7542 u104 104),Z492⟩,⟨Z1400,Z4614,Z1400,Z1400⟩,⟨Z2203,(R Z5352 u20 20),Z2203,Z2203⟩,⟨(R u49 Z2902 49),(R Z6418 u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z818 80),Z3990,(R Z7800 u104 104),(R u80 Z818 80)⟩,⟨(R u93 Z1532 93),Z4837,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z5576,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3089 124),(R (R Z6600 u64 64) u99 99),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),Z6654,(R u1 Z18 1)⟩,⟨(R Z906 u20 20),Z4047,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2395 45),Z5738,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z173,Z3375,(R Z6993 u104 104),Z173⟩,⟨(R u24 Z1096 24),Z4152,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1830,(R (R Z4989 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2550 113),(R Z6068 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3632,Z7313,(R u103 Z335 103)⟩,⟨Z1316,Z4388,Z1316,Z1316⟩,⟨Z2045,(R Z5194 u20 20),Z2045,Z2045⟩,⟨Z2769,(R Z6258 u99 99),Z2769,Z2769⟩⟩,⟨⟨Z555,Z3820,(R (R Z7604 u64 64) u99 99),Z555⟩,⟨Z1450,Z4730,Z1450,Z1450⟩,⟨Z2247,(R Z5401 u20 20),Z2247,Z2247⟩,⟨(R u124 Z2984 124),Z6514,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨Z35,(R Z3235 u64 64),(R Z6700 u64 64),Z35⟩,⟨Z936,(R (R Z4067 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1654 u88 88),(R (R Z4926 u12 12) u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2457 u16 16),(R Z5950 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z207 1),Z3452,(R Z7086 u99 99),(R u1 Z207 1)⟩,⟨(R Z1143 u88 88),Z4208,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1868 u99 99),(R (R Z5011 u12 12) u76 76),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2587 49),Z6108,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3672,Z7498,(R u24 Z363 24)⟩,⟨Z1349,Z4516,Z1349,Z1349⟩,⟨Z2146,Z5296,Z2146,Z2146⟩,⟨(R (R Z2810 u39 39) u56 56),Z6364,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z671,Z3855,(R (R Z7733 u99 99) u104 104),Z671⟩,⟨(R u93 Z1488 93),(R (R Z4749 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5463,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3022 u60 60),Z6546,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R u120 Z3301 120) 124),(R Z6838 u64 64),(R u65 Z67 65)⟩,⟨Z984,(R (R Z4084 u12 12) u76 76),Z984,Z984⟩,⟨Z1749,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1749,Z1749⟩,⟨(R u49 Z2498 49),(R Z5998 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z281,Z3496,(R Z7139 u99 99),Z281⟩,⟨Z1167,(R Z4258 u20 20),Z1167,Z1167⟩,⟨Z1934,(R (R Z5042 u12 12) u76 76),Z1934,Z1934⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6154,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3726,(R Z7530 u64 64),(R u65 Z441 65)⟩,⟨Z1370,Z4583,Z1370,Z1370⟩,⟨Z2183,(R Z5330 u20 20),Z2183,Z2183⟩,⟨(R u120 Z2867 120),Z6388,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u80 Z756 80),Z3883,(R (R Z7770 u99 99) u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),Z4803,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5530,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,(R Z6578 u99 99),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3324,Z6887,(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),(R (R Z4116 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1787 u39 39),(R (R Z4967 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),Z6030,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z298,Z3575,Z7216,Z298⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4318,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R Z1971 u104 104),Z5127,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2687 49),(R Z6204 u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z504,Z3763,Z7546,Z504⟩,⟨Z1408,Z4619,Z1408,Z1408⟩,⟨Z2210,(R Z5362 u20 20),Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z6428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4002,(R (R Z7814 u64 64) u104 104),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1536 93),Z4843,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z5592,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3093 124),(R Z6608 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u64 64),Z6662,(R u65 Z22 65)⟩,⟨Z922,(R (R Z4052 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1593 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2411 109),Z5754,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z180,Z3385,(R Z7003 u99 99),Z180⟩,⟨(R u24 Z1106 24),Z4164,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1834,(R (R Z4993 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6076,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3639,(R Z7319 u64 64),(R u103 Z342 103)⟩,⟨Z1323,Z4416,Z1323,Z1323⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5206 u20 20),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2773 120),Z6272,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z559 u76 76),Z3825,(R Z7689 u104 104),(R Z559 u76 76)⟩,⟨(R Z1460 u76 76),(R (R Z4734 u12 12) u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5417 u20 20),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z2988 124),Z6522,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3260,(R Z6710 u64 64),(R u1 Z39 1)⟩,⟨(R Z960 u20 20),(R (R Z4071 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4931 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5962,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3458,Z7090,Z244⟩,⟨(R Z1147 u88 88),Z4218,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z5016 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2591 49),Z6116,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3690,(R Z7513 u99 99),(R u24 Z372 24)⟩,⟨Z1355,Z4535,Z1355,Z1355⟩,⟨Z2152,Z5312,Z2152,Z2152⟩,⟨(R u120 Z2818 120),(R Z6368 u99 99),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z695 u16 16),Z3866,(R Z7741 u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),Z4759,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),Z5472,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3028 124),Z6556,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z3305 120),Z6842,(R u65 Z71 65)⟩,⟨Z1017,(R (R Z4093 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1753,(R (R Z4952 u12 12) u76 76),Z1753,Z1753⟩,⟨(R u49 Z2504 49),Z6006,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z286,Z3503,(R Z7157 u64 64),Z286⟩,⟨Z1191,(R Z4272 u20 20),Z1191,Z1191⟩,⟨Z1943,(R (R Z5050 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u120 Z2661 120),Z6170,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z459,Z3733,(R Z7534 u99 99),Z459⟩,⟨Z1382,Z4594,Z1382,Z1382⟩,⟨Z2187,(R Z5340 u20 20),Z2187,Z2187⟩,⟨(R u120 (R Z2887 u104 104) 120),(R Z6398 u64 64),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z776,(R (R Z3975 u12 12) u76 76),(R Z7776 u99 99),Z776⟩,⟨(R u29 Z1508 29),Z4816,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z5537,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3081 124),(R Z6586 u99 99),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3328,Z6946,(R u65 Z125 65)⟩,⟨Z1042,(R (R Z4120 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1818,(R (R Z4972 u12 12) u76 76),Z1818,Z1818⟩,⟨Z2522,Z6038,Z2522,Z2522⟩⟩,⟨⟨Z308,Z3587,(R Z7226 u64 64),Z308⟩,⟨(R u29 Z1255 29),Z4332,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5148,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6214,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3769,Z7553,(R Z509 u76 76)⟩,⟨Z1412,Z4655,Z1412,Z1412⟩,⟨Z2225,(R Z5371 u20 20),Z2225,Z2225⟩,⟨Z2946,Z6436,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4013,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1555 29),Z4854,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z5616,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3097 124),(R Z6620 u104 104),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3102 124),Z6632,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4027,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),Z4874,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2365 109),Z5696,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z148,Z3341,Z6952,Z148⟩,⟨(R u93 Z1070 93),Z4132,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,(R (R Z4979 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2527 49),Z6048,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3613,(R (R Z7257 u99 99) u104 104),(R Z324 u39 39)⟩,⟨(R u93 Z1292 93),Z4364,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5164,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2751,(R Z6232 u64 64),Z2751,Z2751⟩⟩,⟨⟨Z531,Z3794,Z7586,Z531⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z4675,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2238,(R Z5377 u20 20),Z2238,Z2238⟩,⟨(R Z2968 u60 60),Z6496,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3206,Z6676,(R u65 Z27 65)⟩,⟨Z927,(R (R (R Z4059 u12 12) u20 20) u76 76),Z927,Z927⟩,⟨(R u24 Z1617 24),(R (R Z4919 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5777,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z190,Z3417,Z7042,Z190⟩,⟨Z1114,Z4188,Z1114,Z1114⟩,⟨Z1858,(R (R Z5001 u12 12) u76 76),Z1858,Z1858⟩,⟨Z2574,Z6086,Z2574,Z2574⟩⟩,⟨⟨Z347,Z3647,Z7491,Z347⟩,⟨Z1332,Z4444,Z1332,Z1332⟩,⟨(R u109 Z2116 109),Z5223,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,Z6288,Z2778,Z2778⟩⟩,⟨⟨Z618,Z3847,(R (R Z7704 u64 64) u99 99),Z618⟩,⟨(R u29 Z1476 29),(R (R Z4739 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2274 124),Z5430,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3011,(R Z6532 u64 64),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3294,(R Z6740 u104 104),(R u1 Z44 1)⟩,⟨Z970,(R (R Z4076 u12 12) u76 76),Z970,Z970⟩,⟨Z1723,(R (R (R Z4938 u12 12) u20 20) u76 76),Z1723,Z1723⟩,⟨(R u80 Z2480 80),Z5978,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z263,Z3465,(R Z7099 u104 104),Z263⟩,⟨(R u24 Z1153 24),Z4246,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z1906 109),(R (R Z5024 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z6134 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3712,Z7520,(R u80 Z390 80)⟩,⟨Z1360,Z4554,Z1360,Z1360⟩,⟨Z2164,(R Z5318 u20 20),Z2164,Z2164⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6376,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u80 Z712 80),Z3876,(R (R Z7747 u64 64) u104 104),(R u80 Z712 80)⟩,⟨(R u93 Z1497 93),Z4782,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z5498,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3033 124),(R Z6566 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u120 Z3310 120),(R (R Z6855 u64 64) u99 99),(R u1 Z91 1)⟩,⟨Z1025,(R (R Z4099 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1758,(R (R Z4957 u12 12) u76 76),Z1758,Z1758⟩,⟨(R u113 Z2510 113),Z6016,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z291,Z3545,Z7186,Z291⟩,⟨(R Z1197 u88 88),(R Z4288 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1949,Z5072,Z1949,Z1949⟩,⟨(R u124 Z2668 124),Z6184,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z478,Z3741,(R Z7539 u104 104),Z478⟩,⟨Z1394,Z4602,Z1394,Z1394⟩,⟨Z2197,(R Z5347 u20 20),Z2197,Z2197⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z6412,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u80 Z812 80),Z3984,(R (R Z7786 u64 64) u99 99),(R u80 Z812 80)⟩,⟨(R u93 Z1529 93),Z4825,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z5557,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3086 124),(R (R Z6597 u64 64) u99 99),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u45 (R u29 Z3115 29) 45),Z6644,(R u1 Z14 1)⟩,⟨Z883,Z4043,Z883,Z883⟩,⟨(R u93 Z1580 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z5715,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3357,(R Z6970 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1083 93),Z4148,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,(R (R Z4984 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z6062,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z332,Z3618,Z7310,Z332⟩,⟨Z1307,Z4380,Z1307,Z1307⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5182,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u120 Z2762 120),Z6250,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z550,Z3800,(R Z7596 u64 64),Z550⟩,⟨Z1444,Z4692,Z1444,Z1444⟩,⟨Z2242,(R Z5388 u20 20),Z2242,Z2242⟩,⟨(R u124 Z2976 124),Z6508,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,(R Z6686 u64 64),(R u65 Z31 65)⟩,⟨Z932,(R (R Z4064 u12 12) u76 76),Z932,Z932⟩,⟨(R u80 Z1644 80),(R (R Z4923 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2440,Z5805,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z195 1),Z3428,Z7082,(R u1 Z195 1)⟩,⟨Z1139,Z4199,Z1139,Z1139⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5006 u12 12) u76 76),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u49 Z2578 49),Z6094,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3663,Z7495,Z357⟩,⟨Z1346,Z4487,Z1346,Z1346⟩,⟨Z2133,Z5262,Z2133,Z2133⟩,⟨Z2787,Z6358,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3852,(R Z7726 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z4744 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2282 124),Z5444,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3017,(R Z6540 u104 104),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z3298 120),(R Z6756 u104 104),(R u65 Z64 65)⟩,⟨Z980,(R (R Z4080 u12 12) u76 76),Z980,Z980⟩,⟨Z1734,(R (R (R Z4942 u12 12) u20 20) u76 76),Z1734,Z1734⟩,⟨(R u49 Z2493 49),Z5992,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z275,Z3491,(R Z7129 u104 104),Z275⟩,⟨(R u24 Z1158 24),Z4251,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1925,(R (R Z5037 u12 12) u76 76),Z1925,Z1925⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6146,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z3719,Z7524,(R u1 Z414 1)⟩,⟨Z1367,Z4565,Z1367,Z1367⟩,⟨Z2178,(R Z5327 u20 20),Z2178,Z2178⟩,⟨(R u103 Z2830 103),Z6380,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3880,(R Z7753 u64 64),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R Z4789 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5522,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,(R (R Z6572 u99 99) u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3320,Z6863,(R u1 Z101 1)⟩,⟨Z1035,(R (R Z4104 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1762,(R (R Z4964 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z6024,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z295,Z3564,(R Z7207 u104 104),Z295⟩,⟨(R u24 Z1204 24),(R Z4310 u20 20),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1967,Z5104,Z1967,Z1967⟩,⟨(R u120 Z2673 120),Z6196,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z495,Z3760,(R Z7543 u104 104),Z495⟩,⟨Z1402,Z4615,Z1402,Z1402⟩,⟨Z2205,(R Z5353 u20 20),Z2205,Z2205⟩,⟨(R u49 Z2907 49),(R Z6420 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z819 80),Z3991,(R Z7801 u104 104),(R u80 Z819 80)⟩,⟨(R u93 Z1533 93),Z4838,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z5580,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3090 124),(R Z6602 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),Z6656,(R u65 Z19 65)⟩,⟨(R Z907 u20 20),Z4048,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z5742,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z174,Z3378,Z6994,Z174⟩,⟨(R u24 Z1098 24),Z4155,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1831,(R (R Z4990 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R Z6070 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3633,Z7314,(R u103 Z336 103)⟩,⟨Z1317,Z4399,Z1317,Z1317⟩,⟨Z2048,(R Z5197 u20 20),Z2048,Z2048⟩,⟨Z2770,(R Z6260 u99 99),Z2770,Z2770⟩⟩,⟨⟨Z556,Z3821,(R Z7605 u104 104),Z556⟩,⟨(R u124 Z1452 124),Z4731,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2253,(R Z5403 u20 20),Z2253,Z2253⟩,⟨(R u124 Z2985 124),Z6516,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3237,Z6704,(R u1 Z36 1)⟩,⟨(R Z957 u20 20),(R (R Z4068 u12 12) u76 76),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4927 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5954,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3454,(R Z7087 u104 104),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),Z4212,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5012 u12 12) u76 76),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u49 Z2588 49),Z6113,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3675,Z7499,(R u24 Z365 24)⟩,⟨Z1350,Z4520,Z1350,Z1350⟩,⟨Z2147,Z5298,Z2147,Z2147⟩,⟨(R u120 Z2815 120),(R Z6365 u99 99),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z688,Z3856,(R Z7734 u99 99),Z688⟩,⟨(R u93 Z1489 93),(R (R Z4750 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5464,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3023 u60 60),Z6548,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3302 124),(R Z6839 u99 99),(R u65 Z68 65)⟩,⟨Z985,(R (R Z4086 u12 12) u76 76),Z985,Z985⟩,⟨Z1750,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1750,Z1750⟩,⟨(R u49 Z2499 49),(R Z6000 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3498,(R (R Z7144 u64 64) u99 99),Z283⟩,⟨Z1186,(R Z4260 u20 20),Z1186,Z1186⟩,⟨Z1936,(R (R Z5045 u12 12) u76 76),Z1936,Z1936⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6156,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3729,(R (R Z7531 u99 99) u104 104),(R u65 Z446 65)⟩,⟨Z1376,Z4584,Z1376,Z1376⟩,⟨Z2184,(R Z5335 u20 20),Z2184,Z2184⟩,⟨(R u120 Z2868 120),Z6390,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u80 Z757 80),Z3885,(R (R Z7773 u99 99) u104 104),(R u80 Z757 80)⟩,⟨(R u29 Z1505 29),Z4804,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5531,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R Z6580 u99 99),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3325,(R Z6893 u104 104),(R u65 Z115 65)⟩,⟨Z1039,(R (R Z4117 u12 12) u76 76),Z1039,Z1039⟩,⟨(R Z1788 u39 39),(R (R Z4968 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6032,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z299,Z3581,Z7217,Z299⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),Z4322,(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R Z1972 u104 104),Z5136,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2693 49),Z6208,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3764,Z7550,(R Z506 u76 76)⟩,⟨Z1409,Z4620,Z1409,Z1409⟩,⟨Z2211,(R Z5363 u20 20),Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z6430,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4004,(R (R Z7816 u64 64) u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1552,Z4849,Z1552,Z1552⟩,⟨(R u109 Z2357 109),Z5603,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3094 124),(R Z6610 u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3181 u64 64),Z6664,(R u65 Z23 65)⟩,⟨Z923,(R (R Z4054 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1594 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2412 109),Z5760,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z183,Z3386,(R (R Z7008 u64 64) u99 99),Z183⟩,⟨(R u24 Z1107 24),Z4170,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1835,(R (R Z4995 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z6078,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3641,Z7321,Z343⟩,⟨Z1327,Z4418,Z1327,Z1327⟩,⟨Z2083,(R Z5207 u20 20),Z2083,Z2083⟩,⟨(R u120 Z2774 120),Z6276,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z560 u76 76),Z3830,Z7690,(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),(R (R (R Z4735 u12 12) u20 20) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z5420,Z2269,Z2269⟩,⟨Z2991,Z6524,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3261,(R Z6712 u64 64),(R u1 Z40 1)⟩,⟨Z962,(R (R Z4072 u12 12) u76 76),Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4932 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2468 80),Z5964,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z247,Z3460,Z7092,Z247⟩,⟨Z1148,Z4220,Z1148,Z1148⟩,⟨(R u45 Z1880 45),(R (R Z5019 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2602 113),Z6120,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3691,(R Z7514 u104 104),(R Z375 u16 16)⟩,⟨Z1356,Z4547,Z1356,Z1356⟩,⟨Z2156,(R Z5314 u20 20),Z2156,Z2156⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6369 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z696,Z3868,(R Z7742 u104 104),Z696⟩,⟨(R u93 Z1493 93),Z4767,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z5474,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3029 124),Z6558,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z87,Z3306,(R Z6847 u64 64),Z87⟩,⟨Z1018,(R (R Z4094 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1754,(R (R Z4953 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2505 49),Z6008,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3505,Z7174,Z287⟩,⟨Z1192,(R Z4273 u20 20),Z1192,Z1192⟩,⟨Z1945,(R (R Z5056 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u124 Z2662 124),Z6172,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z465,Z3735,(R Z7535 u99 99),Z465⟩,⟨Z1383,Z4595,Z1383,Z1383⟩,⟨Z2188,(R Z5341 u20 20),Z2188,Z2188⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6400 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z3976 u12 12) u76 76),(R (R Z7781 u64 64) u99 99),(R u80 Z805 80)⟩,⟨(R u29 Z1509 29),Z4817,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5540,Z2329,Z2329⟩,⟨(R u124 Z3082 124),(R Z6588 u99 99),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3331,Z6948,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z4124,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R (R Z4973 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2523 49),Z6040,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z317,Z3589,Z7246,Z317⟩,⟨Z1278,Z4334,Z1278,Z1278⟩,⟨(R Z1976 u104 104),Z5155,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,Z6216,Z2731,Z2731⟩⟩,⟨⟨(R Z511 u76 76),Z3771,Z7554,(R Z511 u76 76)⟩,⟨Z1413,Z4667,Z1413,Z1413⟩,⟨Z2231,(R Z5372 u20 20),Z2231,Z2231⟩,⟨Z2952,Z6440,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4014,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z4857,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z5652,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3098 124),(R Z6624 u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41231 ok41231)
