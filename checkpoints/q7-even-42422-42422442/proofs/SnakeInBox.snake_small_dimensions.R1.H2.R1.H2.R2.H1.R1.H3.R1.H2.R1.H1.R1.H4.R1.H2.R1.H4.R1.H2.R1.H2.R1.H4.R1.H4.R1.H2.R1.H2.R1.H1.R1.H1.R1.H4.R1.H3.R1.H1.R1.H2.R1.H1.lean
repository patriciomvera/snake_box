import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s38527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304291885280) (lf 7674728341350577111096) (lf 57349)) (node (lf 10773348927599102173188) (lf 7527028272577902870556) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4228309039) (lf 9371900864724097204300) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 1130537662727225452) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624500363) (lf 3408175) (lf 9003074071839315427408) (lf 13624500363)) (node (lf 1053937981860438154) (lf 92369580261406) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311039013063) (lf 1130512367651176462) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564517) (lf 1062968268845580302) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538930286629) (lf 9371864816135868874792) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223437) (lf 16846094368) (lf 6510223437) (lf 6510223437)) (node (lf 68726792233005) (lf 1071975468637208598) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3825410069) (lf 6715326495137909162008) (lf 3825410069) (lf 3825410069)) (node (lf 3825655849) (lf 9371864819434403758126) (lf 3825655849) (lf 3825655849)) (node (lf 119311441649815) (lf 1107986671322202139) (lf 119311441649815) (lf 119311441649815)) (node (lf 65428660084791) (lf 1108013059601661984) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 565253) (lf 3211529) (lf 9003074058645175894072) (lf 565253)) (node (lf 10846928735012546469894) (lf 6715398554930970476572) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 11806492702015303909408) (lf 139652204838996) (lf 11806492702015303909408) (lf 11806492702015303909408)) (node (lf 8523603999) (lf 972855594232954892) (lf 8523603999) (lf 8523603999))) (node (node (lf 13758472325) (lf 3277113) (lf 9445804952201567518828) (lf 13758472325)) (node (lf 11611185293) (lf 7896017198347805163550) (lf 11611185293) (lf 11611185293)) (node (lf 13758980235) (lf 738675560972320788) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 1071938082556870676) (lf 7047274535) (lf 7047274535))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639890) (lf 891802896575283236) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1957999) (lf 828753594659684384) (lf 1957999) (lf 1957999))) (node (node (lf 1286299) (lf 9371720692151699734552) (lf 1286299) (lf 1286299)) (node (lf 101716906541208) (lf 7822338320538517733428) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441666201) (lf 1130538759554515012) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050110474928310) (lf 9002758795676143108132) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 188423) (lf 3293463) (lf 9076734940747651481668) (lf 188423)) (node (lf 1035927981128999046) (lf 7896026204447548293148) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 125908377247941) (lf 129752774959212) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179345) (lf 7231862344203410636812) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10671480967) (lf 3227973) (lf 10671480967) (lf 10671480967)) (node (lf 11142328850567594852366) (lf 116558836432926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 1153059503249293332) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 8560181044298291658772) (lf 15503777959) (lf 15503777959))) (node (node (lf 84022336846697872777953286) (lf 3342711) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 9298077842039919706156) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 1130512369261789222) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679251) (lf 1098979471933243424) (lf 7852679251) (lf 7852679251))) (node (node (lf 990895282651873420) (lf 9297978751853001097240) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564827) (lf 7822338321638029361206) (lf 1564827) (lf 1564827)) (node (lf 679963) (lf 1130531063778312272) (lf 679963) (lf 679963)) (node (lf 141304224653533) (lf 9076734923155465437220) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2751668229) (lf 3178789) (lf 9076734941847163109446) (lf 2751668229)) (node (lf 15637749927) (lf 117658213859356) (lf 15637749927) (lf 15637749927)) (node (lf 126457260597382) (lf 1062934733606715404) (lf 126457260597382) (lf 126457260597382)) (node (lf 1892581) (lf 9076861010750892507148) (lf 1892581) (lf 1892581))) (node (node (lf 12013723795) (lf 3293523) (lf 12013723795) (lf 12013723795)) (node (lf 1433769) (lf 94569274638376) (lf 1433769) (lf 1433769)) (node (lf 5436432455) (lf 1130538756467507222) (lf 5436432455) (lf 5436432455)) (node (lf 128108541313192) (lf 972867689532129302) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 118208171532423) (lf 3506559) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 6715425586424339398702) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1153059504457252902) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 1098987168514752544) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18144022470681) (lf 1245208) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389107765) (lf 9372080996614564446262) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 138005219836022) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953151) (lf 8707745999584586399782) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1161938600137375748) (lf 3187075) (lf 9002893914660080746552) (lf 1161938600137375748)) (node (lf 99517145063557) (lf 92369446043676) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341871) (lf 138552156323916) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1130538762238869612) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3162419) (lf 9445840965605423759440) (lf 42334217805837)) (node (lf 33538124849165) (lf 6715389548831227346974) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 138003205963790) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 9445795893325266255886) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 9371909852132142661672) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 130852286480416) (lf 14027432137) (lf 14027432137)) (node (lf 139104127639725) (lf 9445831926520331796502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 119307280507029) (lf 6715371531134182948888) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638497305) (lf 117659421818926) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164759) (lf 891820488761327684) (lf 135804116164759) (lf 135804116164759)) (node (lf 113039213249465437307715638) (lf 1108015258624950304) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 9445831945212029468728) (lf 2483200005)) (node (lf 100617059377319) (lf 7895990175650529263644) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 139652339056726) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 738667307118886924) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049477) (lf 3506491) (lf 9445840985396633059444) (lf 95118293049477)) (node (lf 15906218125) (lf 7896026205547059920926) (lf 15906218125) (lf 15906218125)) (node (lf 44535388921925) (lf 1130511268542185492) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 6789140490831622602772) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 7896017206044386557996) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135158293) (lf 1130517866685792292) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523735087) (lf 118758396182560) (lf 8523735087) (lf 8523735087))) (node (node (lf 1286173) (lf 7527055291976643887128) (lf 1286173) (lf 1286173)) (node (lf 1007677) (lf 116560312827956) (lf 1007677) (lf 1007677)) (node (lf 123709622395033) (lf 138003206422598) (lf 123709622395033) (lf 123709622395033)) (node (lf 1040507) (lf 8560118002699601379364) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617368583) (lf 3391773) (lf 1071975471724216388) (lf 2617368583)) (node (lf 2751782949) (lf 109961632350236) (lf 2751782949) (lf 2751782949)) (node (lf 1026937276964864197) (lf 738675560435449868) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 141302345474265) (lf 7674674273965792755724) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1171597) (lf 3211591) (lf 1171597) (lf 1171597)) (node (lf 12819226791) (lf 9298122870339612098590) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301381) (lf 1130504671606538262) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621353597059760200) (lf 9445669795834234535956) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87421443301523) (lf 3375485) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 116559775957036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 118758396878886) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 936856480001851424) (lf 16443662547) (lf 16443662547))) (node (node (lf 34636831121423) (lf 7896125281440327368728) (lf 34636831121423) (lf 34636831121423)) (node (lf 2056371) (lf 9371864823832450269238) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1098992666072973339) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345131196) (lf 8707908128071660404772) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1188989886728814596) (lf 3309861) (lf 1153040265151250502) (lf 1188989886728814596)) (node (lf 128105521160357) (lf 1277980) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 1130537656284774412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 828740400520101902) (lf 1990887) (lf 1990887))) (node (node (lf 15944596496403) (lf 3490133) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 7822230227550390878248) (lf 3691421747) (lf 3691421747)) (node (lf 5436399631) (lf 91269867290656) (lf 5436399631) (lf 5436399631)) (node (lf 16040960235) (lf 8781397859094644441110) (lf 16040960235) (lf 16040960235))) (node (node (lf 7895918115861830975622) (lf 6346382606463792283672) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802505322663) (lf 9371756733043346669614) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 1130512370469748792) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664461493) (lf 1044949469739221024) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 53328528793625) (lf 139648178307096) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1062977065811017832) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099733975230) (lf 8781587019075087368230) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 8560226100085774745656) (lf 1138823)) (node (lf 125906229436549) (lf 6715389547731715719196) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325175) (lf 9372081008709192351820) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 1130538762373087342) (lf 794719) (lf 794719))) (node (node (lf 9887797121271134789636) (lf 3506485) (lf 1099008065946943596) (lf 9887797121271134789636)) (node (lf 11068532865973856059404) (lf 9297933719155262193694) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 1130533258372415502) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676901) (lf 972859992816402452) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 3309923) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740181) (lf 138549740404776) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 135250333057056) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 891802890870751264) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118757524684948) (lf 92369177608216) (lf 118757524684948) (lf 118757524684948)) (node (lf 101717107974297) (lf 138550143057966) (lf 101717107974297) (lf 101717107974297)) (node (lf 8191327264458147414166) (lf 138003206406212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 1153052355081388064) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 8781541999571487998020) (lf 11074117765)) (node (lf 127004935774343) (lf 9371729701549977747484) (lf 127004935774343) (lf 127004935774343)) (node (lf 11953868503918762827780) (lf 1835104) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 53332689952801) (lf 891789696731185164) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1171471) (lf 3408193) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 7527172388865490616350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 138003206012948) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577798375) (lf 7674674278363839266836) (lf 16577798375) (lf 16577798375))) (node (node (lf 17044108140551) (lf 3195253) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759956) (lf 9371756731943835041836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 1071946881670430756) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139654017663206) (lf 1153012772662198304) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 85837127663781805736280084) (lf 9297942723055982067736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558540946620442) (lf 1474612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 977398781112287384) (lf 1130533262130511942) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2056427) (lf 7674728330355460833316) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 9076861041537218084932) (lf 10134610055)) (node (lf 7046766631) (lf 112160655638556) (lf 7046766631) (lf 7046766631)) (node (lf 1026937276964839556) (lf 1130511268005314572) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1153045214564942040) (lf 9002839847275296391180) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13959807116) (lf 3391821) (lf 13959807116) (lf 13959807116)) (node (lf 16040583343) (lf 138549069316126) (lf 16040583343) (lf 16040583343)) (node (lf 130306960629957) (lf 138003206029334) (lf 130306960629957) (lf 130306960629957)) (node (lf 1621353597059530792) (lf 828744798566613014) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 100615985504407) (lf 3473789) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 117659287601196) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1130531060959739942) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 1071964470836232224) (lf 16309182643) (lf 16309182643))) (node (node (lf 86441664369572064459407374) (lf 9371864807339775852568) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 9371900852629469298742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 1153059507275825232) (lf 1827019) (lf 1827019)) (node (lf 2089087) (lf 9445804912619148918820) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1138699) (lf 3227943) (lf 9445795924111591833670) (lf 1138699)) (node (lf 3154485291) (lf 139648446742556) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 78067473276942) (lf 7047028807) (lf 7047028807)) (node (lf 7315726437) (lf 1071934784021987342) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 3490135) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 100066832859176) (lf 16308936883) (lf 16308936883)) (node (lf 7449698319) (lf 101163324604448) (lf 7449698319) (lf 7449698319)) (node (lf 16040943787) (lf 8560172038198548529174) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551422750854) (lf 7895909108658213191704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 9297978763947629002798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 138003206307896) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980596) (lf 1153035862406725664) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6509830173) (lf 7822131141761518780444) (lf 6509830173) (lf 6509830173)) (node (lf 16980091053) (lf 138551887888456) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1099005862830047336) (lf 6241820701) (lf 6241820701)) (node (lf 70927023841377) (lf 1098997067475222566) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 9445669815625443835960) (lf 1089541)) (node (lf 1026919682362613892) (lf 94568469331996) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1144019320927797406) (lf 1736788) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523604055) (lf 1153059509691744372) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049483) (lf 3473719) (lf 9076861061328427384936) (lf 95118293049483)) (node (lf 95119232770189) (lf 95668115193886) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1130538755930636302) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 828743699054985236) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 3228009) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 9372080988917983051816) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 140754333728800) (lf 16309199059) (lf 16309199059)) (node (lf 1067481769849749676) (lf 1062939679260966944) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 237595) (lf 7527046284777389129752) (lf 237595) (lf 237595)) (node (lf 101717040857256) (lf 7822239241346715402292) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311441764553) (lf 1130533261996294212) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280365782) (lf 7674593222366639472676) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13221798021) (lf 3326229) (lf 8560226106682844512324) (lf 13221798021)) (node (lf 127005875298439) (lf 98966515908636) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907840344261) (lf 2080894) (lf 125907840344261) (lf 125907840344261)) (node (lf 12987084341976450695200) (lf 1062926485121400844) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 3154370575) (lf 3522881) (lf 3154370575) (lf 3154370575)) (node (lf 34637770711055) (lf 112160789856286) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1130533258775068692) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 9002839851673342902292) (lf 16040911047) (lf 16040911047))) (node (node (lf 30238650327059) (lf 3211639) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 9297978762848117375020) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509764628) (lf 1130504672680280102) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139654017630382) (lf 118759604289568) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 121506572181645) (lf 9297969744653746339864) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548443) (lf 139650057355316) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 1130538759688732742) (lf 1007709) (lf 1007709)) (node (lf 114852675792889672121417788) (lf 8560226089090658467876) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 8560226107782356140102) (lf 13355901063)) (node (lf 7046897705) (lf 116558702215196) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 118757658820620) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 8560226075896518934540) (lf 843877) (lf 843877))) (node (node (lf 5570453523) (lf 3408207) (lf 5570453523) (lf 5570453523)) (node (lf 131403384938639) (lf 9372080983420424912926) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 1130533258909286422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541542600) (lf 1071939182068498454) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 139649520484396) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 1130534359494672422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 118760543928352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999886538786652302) (lf 117657945423896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499741) (lf 1490998) (lf 499741) (lf 499741)) (node (lf 2056403) (lf 138004548747372) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634616894) (lf 8707691956389057855526) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11476770955) (lf 3375405) (lf 1062968273274765392) (lf 11476770955)) (node (lf 15772000427) (lf 7527028273677414498334) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 828747553117241358) (lf 7047094345) (lf 7047094345)) (node (lf 7852630117) (lf 972867688995258382) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980732527781374738436) (lf 3473755) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 108862053597216) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792478797) (lf 8707800033984021921814) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2214797335) (lf 9371648634557661675544) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 109962840309806) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1130533261190987832) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041811574325428) (lf 135254426697760) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29140078370853) (lf 9297870667660967264284) (lf 29140078370853) (lf 29140078370853)) (node (lf 516151) (lf 7896161338824648720460) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 1153059508886437992) (lf 15101305045) (lf 15101305045)) (node (lf 141304359002337) (lf 9445777892120896274470) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 155653) (lf 17249059040) (lf 972885284000137272) (lf 155653)) (node (lf 10773348927599370608644) (lf 7822176177757792567324) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4228309023) (lf 117661435084876) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 1108015258624950299) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 9076861048134287851600) (lf 7453250302387237781643)) (node (lf 1417261) (lf 9297915704756752678942) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 936833944174329870) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1071975468100337678) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 116559507521576) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 127553751547936) (lf 6510223433) (lf 6510223433)) (node (lf 13429720636300764741676) (lf 8781695096670051434518) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 3825475609) (lf 86871619387416) (lf 3825475609) (lf 3825475609)) (node (lf 3825655833) (lf 116559910174766) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 1107986673805738040) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975162423) (lf 1153049056546455584) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 9076861034940148318264) (lf 1409392645)) (node (lf 10847144907794660253702) (lf 7379481341585722294300) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1441222253663977504) (lf 9372081013107238862932) (lf 1441222253663977504) (lf 1441222253663977504)) (node (lf 15101321431) (lf 666609712812425228) (lf 15101321431) (lf 15101321431))) (node (node (lf 11611119757) (lf 3309881) (lf 9076897092324469669996) (lf 11611119757)) (node (lf 15906218149) (lf 98966650126366) (lf 15906218149) (lf 15906218149)) (node (lf 15772246155) (lf 1130494775867523092) (lf 15772246155) (lf 15772246155)) (node (lf 7986864231) (lf 1098959680723746836) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822122132367603810436) (lf 3244397) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 95669054717996) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 936838887815544859) (lf 1744981) (lf 1744981)) (node (lf 8523735147) (lf 882796790993436704) (lf 8523735147) (lf 8523735147))) (node (node (lf 1302683) (lf 6641611576436974796824) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 112162266251316) (lf 516157) (lf 516157)) (node (lf 123709622493385) (lf 1153059506470518852) (lf 123709622493385) (lf 123709622493385)) (node (lf 9372058511608756486326) (lf 9445480653445977653284) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 319495) (lf 3326231) (lf 9445669822222513602628) (lf 319495)) (node (lf 1035927981531652230) (lf 100066027552796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747289221) (lf 138005084799003) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490649) (lf 7674584201973245181964) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11745222791) (lf 3293509) (lf 11745222791) (lf 11745222791)) (node (lf 11745452199) (lf 9298113863140357341214) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871749) (lf 85222217744406) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266164902) (lf 8560226080294565445652) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84023517438318590189256710) (lf 3449251) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508503) (lf 9371864818334892130348) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319253) (lf 936839992360697894) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679219) (lf 1107986671322202144) (lf 7852679219) (lf 7852679219))) (node (node (lf 8117414155484147122316) (lf 9371765728147973521432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056383) (lf 112162400469046) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 1062963871671484496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304224653501) (lf 9445669804630327558180) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4899282969) (lf 3195173) (lf 1044953874094161990) (lf 4899282969)) (node (lf 128105521160359) (lf 9298122869240100470812) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575462789254) (lf 1130533258238197772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1925349) (lf 9076870017950147264524) (lf 1925349) (lf 1925349))) (node (node (lf 14161207443) (lf 3375445) (lf 14161207443) (lf 14161207443)) (node (lf 1417385) (lf 95668786282536) (lf 1417385) (lf 1417385)) (node (lf 5436432399) (lf 1153006726825377814) (lf 5436432399) (lf 5436432399)) (node (lf 128108407095464) (lf 8781388851895389683734) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 118209782210711) (lf 3539327) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 98967723868206) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 882806692436803640) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576181) (lf 1107994367903711264) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2214846493) (lf 138548666662936) (lf 2214846493) (lf 2214846493)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 140751984918555) (lf 1810525) (lf 1810525)) (node (lf 141304358887615) (lf 8781532975879558823974) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 7674737348549831868472) (lf 1106053)) (node (lf 125906229469349) (lf 9297915703657241051164) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 139651667968076) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1153059509154873452) (lf 16980353181) (lf 16980353181))) (node (node (lf 9887652997285959254020) (lf 3375413) (lf 1062977069904658536) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 1044920335231418382) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 9445804900524521013262) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 123156577386536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 138004682096672) (lf 15101206733) (lf 15101206733)) (node (lf 130307900154029) (lf 747687700647411744) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007063) (lf 7379454317788934766616) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825541145) (lf 117659421818926) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 1130512371275055172) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421719) (lf 1153051255569743904) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 7674737355146901635140) (lf 4630683653)) (node (lf 96218610196615) (lf 95667980976156) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 138552827412566) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 747674506507845644) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093893) (lf 3522875) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 100066161770526) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 1130512368053829652) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 7674584206371291693076) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 98967589650476) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327672045589) (lf 118758262923300) (lf 64327672045589) (lf 64327672045589)) (node (lf 13503584176538450182190) (lf 1044926379994693664) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 18143888187405) (lf 7822203197156533583896) (lf 18143888187405) (lf 18143888187405)) (node (lf 516147) (lf 9371900851529957670964) (lf 516147) (lf 516147)) (node (lf 1008925627905638600) (lf 1044943975603830854) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2072827) (lf 8707691955289546227748) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 1153040265017032772) (lf 2617434119)) (node (lf 57727112241189) (lf 7822338307344378200092) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965060) (lf 1130494775330652172) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 141302345474257) (lf 8560117989505461846028) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 14026924173) (lf 3260743) (lf 14026924173) (lf 14026924173)) (node (lf 11745419407) (lf 9371909846634584522782) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323589) (lf 1130511268676403222) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353597059760168) (lf 1153040261795807252) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 100615582834835) (lf 3391869) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855654) (lf 9298113870836938735660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 138003206160422) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 118760409694240) (lf 16443662515) (lf 16443662515))) (node (node (lf 86440483642843358226989070) (lf 112160387203096) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1400987) (lf 7896161326730020814902) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1098992666543030352) (lf 2056413) (lf 2056413)) (node (lf 9445872513900345000124) (lf 9003056033251550101540) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9740205152083657146372) (lf 3326245) (lf 8781695123058330501190) (lf 9740205152083657146372)) (node (lf 15637881001) (lf 138548935098396) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 1130538755796418572) (lf 4899528773) (lf 4899528773)) (node (lf 1990891) (lf 936826793187606542) (lf 1990891) (lf 1990891))) (node (node (lf 46731190509587) (lf 3539285) (lf 46731190509587) (lf 46731190509587)) (node (lf 11289920813158069854226) (lf 98967321215016) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 7449747471) (lf 137999849668640) (lf 7449747471) (lf 7449747471)) (node (lf 15906726091) (lf 7674674279463350894614) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551489900690) (lf 6420169582758764707864) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 7896026214343152943150) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 936849885817864248) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 1062963868517138464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6509830175) (lf 9372080980121890029592) (lf 6509830175) (lf 6509830175)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 1130533264412213352) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099197104318) (lf 9002947947960004640806) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8707800052675719594040) (lf 1204359)) (node (lf 810742502202318980) (lf 7822194192156302082076) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819226783) (lf 117661971955796) (lf 12819226783) (lf 12819226783)) (node (lf 8523620447) (lf 1153052355081388059) (lf 8523620447) (lf 8523620447))) (node (node (lf 10537246859) (lf 3359031) (lf 1108015265201700972) (lf 10537246859)) (node (lf 11611234469) (lf 9371720695450234617886) (lf 11611234469) (lf 11611234469)) (node (lf 1044953874296258756) (lf 1071941932995690510) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443547845) (lf 8559964871516177481748) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 3342691) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 139649252048936) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 135248185573408) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 936838887815544864) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118759605084310) (lf 6420241640352802766872) (lf 118759605084310) (lf 118759605084310)) (node (lf 101717107875993) (lf 138550143057966) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002144061571222) (lf 1044942876092203076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 1108019656671526944) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221601413) (lf 3244303) (lf 9002902928456405270596) (lf 13221601413)) (node (lf 100617059360903) (lf 6715425576528734748700) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940561512800755716) (lf 138553498501216) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 70925010214945) (lf 936825693675978764) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 25840603750411) (lf 3440961) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433647) (lf 109961766567966) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 1044920335634071572) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 972878684514353172) (lf 15638257863) (lf 15638257863))) (node (node (lf 30238650343447) (lf 3277173) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 7822239236948668891180) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 1153011674963247140) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144045712696983726) (lf 882806686598234144) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85837127663781805736280076) (lf 9371729699350954491928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 138550545711156) (lf 1564861) (lf 1564861)) (node (lf 1008925627905540248) (lf 1071965573368102982) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 8781532974780047196196) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 9445795923012080205892) (lf 11208351879)) (node (lf 3825541157) (lf 9298077833243826683932) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 891797947766325260) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942032) (lf 9445561705045130936332) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1204243) (lf 3457357) (lf 1204243) (lf 1204243)) (node (lf 16040452239) (lf 139648580960286) (lf 16040452239) (lf 16040452239)) (node (lf 130305886822541) (lf 1044920335768289302) (lf 130305886822541) (lf 130305886822541)) (node (lf 1621353596925313064) (lf 882787994900365334) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669491) (lf 9298122878036193493036) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 1062940781927301158) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 1107993268392067104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 116558433779736) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 127557845606504) (lf 2056415) (lf 2056415)) (node (lf 70927023792239) (lf 7674674288259443916838) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1006739467) (lf 3260711) (lf 9076870049835984470086) (lf 1006739467)) (node (lf 3154468875) (lf 9372080982320913285148) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 85221680873486) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 1107963581577822222) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 3359067) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 9371765736944066543656) (lf 12282388627) (lf 12282388627)) (node (lf 6375923727) (lf 138001057775648) (lf 6375923727) (lf 6375923727)) (node (lf 15772246187) (lf 8781532967083465801750) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 9371765740242601426990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248573974) (lf 1044936279022436408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513849524) (lf 127557845188640) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6509830169) (lf 7895918118056491204636) (lf 6509830169) (lf 6509830169)) (node (lf 16980091037) (lf 139651399532616) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1130537662458789992) (lf 8389369933) (lf 8389369933)) (node (lf 8658083965) (lf 1153040263003766822) (lf 8658083965) (lf 8658083965))))) (node (node (node (node (lf 106501) (lf 3514795) (lf 1071975470918910008) (lf 106501)) (node (lf 1026919682631049348) (lf 9297933718055750565916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8657510433) (lf 138552693194836) (lf 8657510433) (lf 8657510433)) (node (lf 6376054815) (lf 1153056753127964699) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 3506487) (lf 9445804950002544263272) (lf 112710479093899)) (node (lf 130303739125925) (lf 95668115193886) (lf 130303739125925) (lf 130303739125925)) (node (lf 630859) (lf 1153059502846640142) (lf 630859) (lf 630859)) (node (lf 7449944167) (lf 936830091722489876) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670533) (lf 3260777) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 6641611587432091074604) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413930401964) (lf 1071946878649925664) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 253979) (lf 94568200896536) (lf 253979) (lf 253979)) (node (lf 101717040857240) (lf 100067638165556) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441764505) (lf 1071964473856475204) (lf 119311441764505) (lf 119311441764505)) (node (lf 1144050111280365750) (lf 972868789983297572) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 882795696851353733) (lf 3162391) (lf 8707800059272789360708) (lf 882795696851353733)) (node (lf 819750800968704134) (lf 98966515908636) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 112713432342661) (lf 139654889193596) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194929471084095471648) (lf 1071933684510359564) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9961448981879698046982) (lf 3547567) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1071941933398343700) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 9076626827968315326484) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796967) (lf 9371765739143089799212) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 882796796832153638) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144045712696983726) (lf 1044936275599491104) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 846763051944411276) (lf 9371756720948718764056) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056381) (lf 9372080995515052818484) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 1153059506604736582) (lf 778323) (lf 778323)) (node (lf 114852565098911132447113276) (lf 8707800041680603316260) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 8707800060372300988486) (lf 13356032135)) (node (lf 11342766245) (lf 9298113862040845713436) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497927) (lf 138003205947404) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 1044953870201847820) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 6420241649148895789096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 1071941933532561430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108541542568) (lf 1107967979624333334) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 100615985488019) (lf 3408255) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 1130537658029604902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781667380) (lf 1044943972181000224) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 999903581552459926) (lf 117657945423896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1024061) (lf 139650191573046) (lf 1024061) (lf 1024061)) (node (lf 1728667) (lf 138004682965102) (lf 1728667) (lf 1728667)) (node (lf 115457138711704186097745982) (lf 8781478932684030279718) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13624254603) (lf 3391789) (lf 1071975472529522768) (lf 13624254603)) (node (lf 11745452171) (lf 7822176178857304195102) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 1130504671069667342) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 972885281181564942) (lf 7315693637) (lf 7315693637))) (node (node (lf 83418980840616371656237074) (lf 3490139) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339638579237) (lf 9298059825442386935848) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054862) (lf 138001997414432) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68726792478765) (lf 8781587010278994346006) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 31338296188951) (lf 6198817661073102192664) (lf 31338296188951) (lf 31338296188951)) (node (lf 3825655861) (lf 112161863598126) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 1071957876786708536) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 140751984918560) (lf 2023543) (lf 2023543))) (node (node (lf 10773132750418941878276) (lf 9371657643955939688476) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 516143) (lf 116561923440716) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 1071986464089030764) (lf 15101305037) (lf 15101305037)) (node (lf 141304291885280) (lf 9076861025044543668262) (lf 141304291885280) (lf 141304291885280)))))) (node (node (node (node (node (lf 90119) (lf 17249042656) (lf 8707746009480191049784) (lf 90119)) (node (lf 99517413531813) (lf 7895963154052764991516) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 9298122895628379537484) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 1108015261108060268) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3506479) (lf 9445795929609149972560) (lf 1155085)) (node (lf 24741897609229) (lf 9371702681051725103134) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 1130517865209397262) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 1153040261393154062) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 116559507521576) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513262256791060552) (lf 138004279394336) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 110016824868412175078228012) (lf 9076861016248450646038) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10330428900450345598996) (lf 86871619387416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639465) (lf 116559910174766) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 1130538758749208632) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1071986461069115424) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 9445795916415010439224) (lf 2483134469)) (node (lf 10847144912192706764806) (lf 7527055294175667142684) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441222253663944736) (lf 1753174) (lf 1441222253663944736) (lf 1441222253663944736)) (node (lf 17114603743) (lf 6789068428839538032652) (lf 17114603743) (lf 17114603743))) (node (node (lf 13758603405) (lf 3359035) (lf 9445831973799331790956) (lf 13758603405)) (node (lf 12684992653) (lf 98966650126366) (lf 12684992653) (lf 12684992653)) (node (lf 128656552321162) (lf 1130504671472320532) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449927751) (lf 1107966880112705556) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309074) (lf 3260781) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 9297942734051098345516) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 936838892849070116) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449960495) (lf 891803990382395424) (lf 7449960495) (lf 7449960495))) (node (node (lf 1269907) (lf 6715398552731947221016) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 112162266251316) (lf 499763) (lf 499763)) (node (lf 123709622493337) (lf 1130517868967493702) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056315) (lf 7674674287159932289060) (lf 2056315) (lf 2056315)))) (node (node (node (lf 581639) (lf 3424537) (lf 1044953873959944260) (lf 581639)) (node (lf 1384489) (lf 9371765730346996776988) (lf 1384489) (lf 1384489)) (node (lf 125907840311429) (lf 1130484879725854732) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490641) (lf 8560027917512914272268) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745353871) (lf 3342661) (lf 11745353871) (lf 11745353871)) (node (lf 11745452175) (lf 117658348077086) (lf 11745452175) (lf 11745452175)) (node (lf 112713566560397) (lf 738675561106538518) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 8707800032884510294036) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 7896161321232462676012) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 1130517866820010022) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986896979) (lf 1153022668266995744) (lf 7986896979) (lf 7986896979))) (node (node (lf 1302559) (lf 7896107267041817853976) (lf 1302559) (lf 1302559)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 1130533262801600592) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 1044953871812460580) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1188972293469028356) (lf 3227941) (lf 1062968272603676742) (lf 1188972293469028356)) (node (lf 12416524453) (lf 9371909845535072895004) (lf 12416524453) (lf 12416524453)) (node (lf 126458200121478) (lf 1071941932861472780) (lf 126458200121478) (lf 126458200121478)) (node (lf 1990885) (lf 9445804899425009385484) (lf 1990885) (lf 1990885))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11678351528) (lf 9371729708147047514152) (lf 11678351528) (lf 11678351528)) (node (lf 6376005703) (lf 1153059503383511062) (lf 6376005703) (lf 6376005703)) (node (lf 1925227) (lf 7305658333195195957270) (lf 1925227) (lf 1925227))) (node (node (lf 118209782145159) (lf 5829873772398985314328) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 98967723868206) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 1130511270958104632) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706483601589) (lf 1153030364848504864) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 53328528793629) (lf 139648178307096) (lf 53328528793629) (lf 53328528793629)) (node (lf 8389107757) (lf 112163608428616) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 140751984918651) (lf 6510321749) (lf 6510321749)) (node (lf 9445881521099734106334) (lf 8560226090190170095654) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8781541992974418231352) (lf 1138821)) (node (lf 99517413499013) (lf 9371702679952213475356) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 138552156323916) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1130537662861443182) (lf 1826911) (lf 1826911))) (node (node (lf 9887797112474035109892) (lf 3391797) (lf 1071984269159415912) (lf 9887797112474035109892)) (node (lf 11068316684945203691532) (lf 94568603549726) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668971721) (lf 1130531059349127182) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 6789077440436839301140) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321931657349) (lf 3162467) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 123156577386536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 134150821412896) (lf 15101206729) (lf 15101206729)) (node (lf 139104127590605) (lf 828752495148040224) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 119309428007061) (lf 7895963151853741735960) (lf 119309428007061) (lf 119309428007061)) (node (lf 11511025036863824265240) (lf 9371909855430677545006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804116066455) (lf 1130517868833275972) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 1099009158747635744) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 972886384317087812) (lf 4630814725)) (node (lf 100616656707719) (lf 95667980976156) (lf 100616656707719) (lf 100616656707719)) (node (lf 55531042086981) (lf 139652339056726) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587295) (lf 828739301008474124) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3350935) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884133) (lf 100066161770526) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 1130517865612050452) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 7231952420594004721684) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 98967589650476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 1044925283906158628) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 1071947978161569824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85835946946058649289785356) (lf 95667712540696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516123) (lf 117659824472116) (lf 516123) (lf 516123)) (node (lf 8265118743802991411352) (lf 1130531063107223622) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2089211) (lf 8781478931584518651940) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764917767) (lf 3473693) (lf 8781695121958818873412) (lf 4764917767)) (node (lf 3825541159) (lf 7896125283639350624284) (lf 3825541159) (lf 3825541159)) (node (lf 1026932878649892996) (lf 1130504670935449612) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345441489) (lf 8707691942095406694412) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1712271) (lf 3293511) (lf 1712271) (lf 1712271)) (node (lf 16040452263) (lf 123155906297886) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 1130512368188047382) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 9076861015148939018260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118207768879251) (lf 3416479) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 9371900847131911159852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 1044926383417786406) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 1044942872669356064) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572614550798358) (lf 112160387203096) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2056363) (lf 116560447045686) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1130537660848177232) (lf 1810587) (lf 1810587)) (node (lf 9445872513899808129212) (lf 9445777891021384646692) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1188989886728962054) (lf 3162407) (lf 9445777909713082318918) (lf 1188989886728962054)) (node (lf 1044936279962468516) (lf 139648446742556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874311) (lf 1153059502712422412) (lf 57729796874311) (lf 57729796874311)) (node (lf 133056612319460) (lf 118756785520654) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 7379517376979811090472) (lf 12282405043) (lf 12282405043)) (node (lf 7449698375) (lf 101158828113947) (lf 7449698375) (lf 7449698375)) (node (lf 15906726059) (lf 8781478923887937257494) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026202252887867526) (lf 7526974227183351070744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672326) (lf 1130517868027969592) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 134705544077493) (lf 1071971067906097184) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2214830105) (lf 6198817663272125448220) (lf 2214830105) (lf 2214830105)) (node (lf 16980091061) (lf 123158724870216) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1071984265065775208) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 9445669805729839185958) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 8781587028970692018232) (lf 1204363)) (node (lf 1026919682631073957) (lf 7895981168451274506268) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325167) (lf 117661971955796) (lf 17114325167) (lf 17114325167)) (node (lf 6510338079) (lf 1153059509289091182) (lf 6510338079) (lf 6510338079))) (node (node (lf 11610988683) (lf 3408183) (lf 1153056759033626742) (lf 11610988683)) (node (lf 11611234445) (lf 7527055295275178770462) (lf 11611234445) (lf 11611234445)) (node (lf 1044953874766045382) (lf 1130534357884059662) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16443547813) (lf 8781325800401094754324) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 3178857) (lf 117108257235077) (lf 117108257235077)) (node (lf 99517816152213) (lf 138549740404776) (lf 99517816152213) (lf 99517816152213)) (node (lf 12470512451469814947858) (lf 138005219033120) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1135037413930598604) (lf 118758261948448) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118759605084308) (lf 6641602569237720039448) (lf 118759605084308) (lf 118759605084308)) (node (lf 101716973658265) (lf 139649654702126) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076798001593970114710) (lf 1130531062973005892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 1153055653616320544) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 9445624786226239815748) (lf 11074183301)) (node (lf 127005875364007) (lf 7527082315773431414812) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565910847266820) (lf 139653010145376) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 12987084341976450695248) (lf 118756651302924) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 2080497675) (lf 3473729) (lf 2080497675) (lf 2080497675)) (node (lf 25841409253391) (lf 109961766567966) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 1130531059751780372) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 8560117993903508357140) (lf 15638257831) (lf 15638257831))) (node (node (lf 47830836387863) (lf 3309941) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 7896026213243641315372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308434414017740820) (lf 1153059504323035172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 131407344877742) (lf 891813885987192864) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 85837127663780156267462668) (lf 7379508360984463310872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548467) (lf 139650057355316) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1130534361642156102) (lf 778333) (lf 778333)) (node (lf 70926889558125) (lf 7674737337554715590692) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 9445831951809099235396) (lf 13355835527)) (node (lf 57728185999397) (lf 7896161312436369653788) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839069255) (lf 1130512367516958732) (lf 5839069255) (lf 5839069255)) (node (lf 1153045214564909264) (lf 972885281047347212) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1543675923) (lf 3490125) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971431) (lf 138549069316126) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 1130531059885998102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608430249) (lf 118757322391574) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 100615582834823) (lf 3539325) (lf 100615582834823) (lf 100615582834823)) (node (lf 105015777091751) (lf 1409068) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 1130533259983028262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 1153029265336860704) (lf 2007157) (lf 2007157))) (node (node (lf 122608365592727) (lf 116558433779736) (lf 122608365592727) (lf 122608365592727)) (node (lf 499765) (lf 117659958689846) (lf 499765) (lf 499765)) (node (lf 1826971) (lf 138004280311912) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634747998) (lf 972878685722312742) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2885804043) (lf 3309863) (lf 9445804931310846591046) (lf 2885804043)) (node (lf 11745468587) (lf 6420223629252828135454) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 738675560569667598) (lf 5436416069) (lf 5436416069)) (node (lf 7047258181) (lf 1152999578522615822) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801187861) (lf 3391835) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 7527172394363048755240) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 107762541953056) (lf 7449665551) (lf 7449665551)) (node (lf 9224444023324234301610) (lf 9076680872263355498518) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910037) (lf 85772107743256) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 7527172397661583638574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1130531062167699512) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 129756868476960) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10625756950164884652056) (lf 86871887822876) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1135011022027194524) (lf 138551887888456) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6241755165) (lf 1130538761970434152) (lf 6241755165) (lf 6241755165)) (node (lf 8658083937) (lf 8707908129171172032550) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 172037) (lf 3547567) (lf 8707908139066776682552) (lf 172037)) (node (lf 1368103) (lf 9371720694350722990108) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010400) (lf 139652204838996) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1040479) (lf 1153056754939986038) (lf 1040479) (lf 1040479))) (node (node (lf 10537246853) (lf 3178809) (lf 9445831971600308535400) (lf 10537246853)) (node (lf 130303739125901) (lf 9297942726354516951070) (lf 130303739125901) (lf 130303739125901)) (node (lf 614411) (lf 698140415546802196) (lf 614411) (lf 614411)) (node (lf 7986815079) (lf 118757188173844) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136348821) (lf 3309929) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 6715398563727063498796) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1107975676205760544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 221203) (lf 94568200896536) (lf 221203) (lf 221203)) (node (lf 833265998702641304) (lf 9371765743541136310324) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622509769) (lf 1130534361507938372) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280234678) (lf 8560036937906308562980) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1105927) (lf 3211543) (lf 8781587035567761784900) (lf 1105927)) (node (lf 1035927981531660455) (lf 9371756723147742019612) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111478853765) (lf 139654889193596) (lf 117111478853765) (lf 117111478853765)) (node (lf 12987084341976450596896) (lf 1107962482066194444) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 10671480971) (lf 3178821) (lf 10671480971) (lf 10671480971)) (node (lf 11142112669538808283150) (lf 7896161313535881281566) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344237589254090412032012) (lf 1130534358286712852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 9445561709443177447444) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832446984211) (lf 3277175) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638441930791) (lf 7822338316140471222316) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771155) (lf 1130511269750145062) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990771) (lf 1062950674377408544) (lf 1990771) (lf 1990771))) (node (node (lf 990878240020267148) (lf 7527091320773662916632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564851) (lf 7896107283534492270646) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 138003206504528) (lf 1007711) (lf 1007711)) (node (lf 141304224719085) (lf 8781587017975575740452) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 891803995751956615) (lf 3522847) (lf 8781587036667273412678) (lf 891803995751956615)) (node (lf 101716168335525) (lf 9371900838335818137628) (lf 101716168335525) (lf 101716168335525)) (node (lf 126458200129735) (lf 1044920335097200652) (lf 126458200129735) (lf 126458200129735)) (node (lf 942183) (lf 1071975467966119948) (lf 942183) (lf 942183))) (node (node (lf 12013707411) (lf 3244369) (lf 12013707411) (lf 12013707411)) (node (lf 11745468585) (lf 7527046293573482151976) (lf 11745468585) (lf 11745468585)) (node (lf 8707854107422429315212) (lf 1130534358420930582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 1153003976569126934) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118208171532435) (lf 3441023) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1130538757541249062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 1062958370958917664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999903581552459918) (lf 123155503644696) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 138550679928886) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 134154915373172) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 9445561719338782097446) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11476787339) (lf 3457325) (lf 8707908152260916215888) (lf 11476787339)) (node (lf 15772016811) (lf 8264898036627138740254) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 1130511268139532302) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693605) (lf 972886380693209102) (lf 7315693605) (lf 7315693605))) (node (node (lf 83418980840614172431630340) (lf 3539291) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 9371846801737359360040) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712209) (lf 114359611818016) (lf 1712209) (lf 1712209)) (node (lf 59930564993069) (lf 9002947939163911618582) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 3825410071) (lf 6420178589958019465240) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 112161863598126) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 1130534360702631992) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975260759) (lf 1062977062656868384) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10773348927599370633253) (lf 6346436651858344083484) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 516127) (lf 116561923440716) (lf 516127) (lf 516127)) (node (lf 16980386013) (lf 1130534364192292972) (lf 16980386013) (lf 16980386013)) (node (lf 17249059068) (lf 9445804913718660546598) (lf 17249059068) (lf 17249059068)))))) (node (node (node (node (node (lf 155659) (lf 3162371) (lf 8781532985775163473976) (lf 155659)) (node (lf 125905692598437) (lf 92369446043676) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 1671244) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1108015258960576620) (lf 16980353229) (lf 16980353229))) (node (node (lf 42333143932939) (lf 3522863) (lf 9445831958406169002064) (lf 42333143932939)) (node (lf 59926403964941) (lf 6420241643651337650206) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013061) (lf 118757658837006) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 9076861011850404134926) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 117659019165736) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556937) (lf 129752774836256) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127639757) (lf 9445804904922567524374) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 101715094462613) (lf 6641584554839210524696) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 9371900848231422787630) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1153059505665212472) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 1099008059235991584) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 9076870042139403075640) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 7822203199355556839452) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1441222253529727008) (lf 138552827412566) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 15101321375) (lf 7674521151578461880332) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758734477) (lf 3391803) (lf 9445840982098098176110) (lf 13758734477)) (node (lf 15906349229) (lf 9297969747952281223198) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 882790749048438804) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 1153002877057499156) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460773) (lf 9371729710346070769708) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 936838890701586468) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735143) (lf 936839987327189024) (lf 8523735143) (lf 8523735143))) (node (node (lf 1269899) (lf 7379481339386699038744) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 7896161325630509187124) (lf 499755) (lf 499755)) (node (lf 119311307448473) (lf 118760544624710) (lf 119311307448473) (lf 119311307448473)) (node (lf 1024123) (lf 972878685588095012) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3375389) (lf 1062968272469459012) (lf 1543626759)) (node (lf 31338833174565) (lf 109961632350236) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 85221546655756) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890961617) (lf 7231952416195958210572) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 783713206178758790) (lf 3162439) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040452267) (lf 117658348077086) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 57731139051561) (lf 8781587009179482718228) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 84023517546408279848181766) (lf 3219847) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007239381) (lf 118758397141030) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577896691) (lf 891820483057057824) (lf 16577896691) (lf 16577896691))) (node (node (lf 18144022421519) (lf 7822338305145354944536) (lf 18144022421519) (lf 18144022421519)) (node (lf 1466523) (lf 9298077847537477845046) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130534362313244752) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131228) (lf 1071975469576732708) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1188989885655072772) (lf 3260709) (lf 1071975471858434118) (lf 1188989885655072772)) (node (lf 15637749925) (lf 123155772080156) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1130534357749841932) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 675618011578810382) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 7379508369780556333096) (lf 1466419) (lf 1466419)) (node (lf 7449747527) (lf 90170355646496) (lf 7449747527) (lf 7449747527)) (node (lf 7449976939) (lf 972868789043773462) (lf 7449976939) (lf 7449976939))) (node (node (lf 6715326495144419672198) (lf 6198808653873847435288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 9297969756748374245422) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 891813891691561016) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 118761215098912) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2214846489) (lf 138548666662936) (lf 2214846489) (lf 2214846489)) (node (lf 8389107741) (lf 116561655005256) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 140754334449792) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106302) (lf 8707800042780114944038) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 9002902921859335503928) (lf 1204357)) (node (lf 125906229502117) (lf 6641602571436743295004) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 139651667968076) (lf 12819292319) (lf 12819292319)) (node (lf 6510338135) (lf 1108016360619688046) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887797121270128132100) (lf 3424565) (lf 1071986468182671468) (lf 9887797121270128132100)) (node (lf 11068532865973856059428) (lf 94568603549726) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 972891882211819716) (lf 1062934733740933134) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906676933) (lf 7674521155976508391444) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339658901) (lf 3195235) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 1376296) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 135247849324571) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127590573) (lf 882795691481792544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101165338640532) (lf 92369177608216) (lf 101165338640532) (lf 101165338640532)) (node (lf 101717107974313) (lf 1425454) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061571270) (lf 118760410406980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 1108016358136594464) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000375941) (lf 3260685) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 127005875314855) (lf 9297942725255005323292) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412128261) (lf 9372081014206750490710) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 882782497342226444) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 3375425) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 9371765731446508404766) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 118757658886164) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 7305739396888977145876) (lf 16040927463) (lf 16040927463))) (node (node (lf 17044108140563) (lf 3178869) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 9297969755648862617644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 1062939682415673380) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773452463) (lf 1107976775717404704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85837127537679366701088780) (lf 95667712540696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 417835) (lf 9371909858729212428340) (lf 417835) (lf 417835)) (node (lf 1008925627905638552) (lf 1062958374113345606) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056435) (lf 9445561718239270469668) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4765048839) (lf 3490077) (lf 9445777908613570691140) (lf 4765048839)) (node (lf 57728185999399) (lf 112160655638556) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276696404100) (lf 882790748511567884) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1013431976714764496) (lf 8781478918390379118604) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1712269) (lf 3342663) (lf 1712269) (lf 1712269)) (node (lf 12819226767) (lf 1294366) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323533) (lf 118757658902550) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282128667113555558440) (lf 9445804903823055896596) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87421443301511) (lf 3441021) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957927) (lf 117659287601196) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 1044926381270302758) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 1062957271447273504) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572614550798350) (lf 9298077831044803428376) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2056347) (lf 116560447045686) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130538760359821392) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 9076861023945032040484) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1188989886728962052) (lf 3211559) (lf 9076861042636729712710) (lf 1188989886728962052)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 698139315632504846) (lf 5436416071) (lf 5436416071)) (node (lf 1876069) (lf 1044913185855111182) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 3424599) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 7896026211044618059816) (lf 12148170899) (lf 12148170899)) (node (lf 5033746447) (lf 101165472088096) (lf 5033746447) (lf 5033746447)) (node (lf 16040943819) (lf 9445561710542689075222) (lf 16040943819) (lf 16040943819))) (node (node (lf 7896026205551489900678) (lf 7822122132363240767512) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 100067235512366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617996332616565440534) (lf 118759605100600) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1135041812513980628) (lf 1107999865461932064) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 53328528777241) (lf 7526983236581629083676) (lf 53328528777241) (lf 53328528777241)) (node (lf 12684992669) (lf 1638472) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1130534363923857512) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 1044953871946678310) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 80273610948740) (lf 3449251) (lf 9002947957855609290808) (lf 80273610948740)) (node (lf 1026915284316102788) (lf 94568469331996) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 17114325151) (lf 9371909876321398472788) (lf 17114325151) (lf 17114325151)) (node (lf 778327) (lf 1130538762775740532) (lf 778327) (lf 778327))) (node (node (lf 13758472331) (lf 3424567) (lf 9003074085033454960744) (lf 13758472331)) (node (lf 15906218155) (lf 7895990176750040891422) (lf 15906218155) (lf 15906218155)) (node (lf 1044953874766045380) (lf 1130537656418992142) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15369543845) (lf 9445408587055846572052) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136316053) (lf 3211625) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573477) (lf 139649252048936) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 140747891277856) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598572) (lf 1044925280483049504) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1269787) (lf 6715389545532692463640) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 9372080992216517935150) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709622509781) (lf 1062957274601717828) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805189939383) (lf 6789149506826970382372) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 972891881875308612) (lf 13221666949)) (node (lf 127005338427527) (lf 7896017197248293535772) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747322053) (lf 2064508) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600452128) (lf 1044912086343483404) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 3154239499) (lf 3506497) (lf 3154239499) (lf 3154239499)) (node (lf 61026049810447) (lf 7896125284738862252062) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 1062934734143586324) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 8781478922788425629716) (lf 16577847527) (lf 16577847527))) (node (node (lf 47832447000599) (lf 3162487) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 100067101294636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 828753601303609382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139654017663150) (lf 936849882931986464) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 103914386137229) (lf 98966247473176) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 138550545711156) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 1130537660177088582) (lf 761939) (lf 761939)) (node (lf 114852675792889672658288700) (lf 972891879727824932) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 972891882009526342) (lf 11208417415)) (node (lf 7046766629) (lf 116558702215196) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504451858438) (lf 1130517865075179532) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1153045214430691536) (lf 7674737324360576057356) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 5570207763) (lf 3359055) (lf 5570207763) (lf 5570207763)) (node (lf 131403384971407) (lf 139648580960286) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 1062934734277804054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108474212521) (lf 1044917583901622294) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 118207768879239) (lf 3359103) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091735) (lf 138550008840236) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 1071947981182058534) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329415253) (lf 936857579513495584) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 855771350710796430) (lf 9371900836136794882072) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499757) (lf 9371909859828724056118) (lf 499757) (lf 499757)) (node (lf 1728715) (lf 129756868862060) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186634747966) (lf 8560118003799113007142) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9597722763) (lf 3326247) (lf 1044953874765250640) (lf 9597722763)) (node (lf 11611234443) (lf 7379454321087469649950) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 1130494775464869902) (lf 7047028805) (lf 7047028805)) (node (lf 7047258149) (lf 7674584203072756809742) (lf 7047258149) (lf 7047258149))) (node (node (lf 83417800140907063963435012) (lf 3440987) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1089971177462849682) (lf 109962437656616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12322920488879407054918) (lf 138001863180320) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1941613) (lf 8560226081394077073430) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 9297861658262689251352) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 109962840309806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 1062950677531951160) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298262528114529304756) (lf 130856380121120) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 86871887822876) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1153049058358591592) (lf 8389369885) (lf 8389369885)) (node (lf 8658067553) (lf 9003056034351061729318) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 303109) (lf 3178761) (lf 9445777902016500924472) (lf 303109)) (node (lf 30239724216359) (lf 6641611578635998052380) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441222253663977528) (lf 138552693194836) (lf 1441222253663977528) (lf 1441222253663977528)) (node (lf 778271) (lf 1153059509825962102) (lf 778271) (lf 778271))) (node (node (lf 11610988677) (lf 3211577) (lf 9076870070726705397868) (lf 11610988677)) (node (lf 12684992677) (lf 9371729702649489375262) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 85222083526676) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 1044916484389994516) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136283269) (lf 3342697) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 7822203208151649861676) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 882795697320525860) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413527748780) (lf 1153011673150554144) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 221195) (lf 9297933715856727310360) (lf 221195) (lf 221195)) (node (lf 101717040758936) (lf 109963242962996) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709622509721) (lf 1130537660042870852) (lf 123709622509721) (lf 123709622509721)) (node (lf 1112522164304265398) (lf 8707610890496253411364) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 122887) (lf 3277079) (lf 9002947964452679057476) (lf 122887)) (node (lf 1035923583082487942) (lf 7822239228152575868956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907571875973) (lf 16846094363) (lf 125907571875973) (lf 125907571875973)) (node (lf 12987084341976316379168) (lf 1152998479010988044) (lf 12987084341976316379168) (lf 12987084341976316379168))) (node (node (lf 11745222795) (lf 3195205) (lf 11745222795) (lf 11745222795)) (node (lf 11142328850567594852390) (lf 116558836432926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947084) (lf 1130538756333289492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 8781532965983954173972) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 3309943) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 112161729380396) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 891803996086911014) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 1071957873766367264) (lf 7986913395) (lf 7986913395))) (node (node (lf 990895282651873428) (lf 100065759117336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1044949473161969744) (lf 680011) (lf 680011)) (node (lf 141304224719037) (lf 9002947946860493013028) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4899151879) (lf 3244321) (lf 9002947965552190685254) (lf 4899151879)) (node (lf 12416524455) (lf 117658213859356) (lf 12416524455) (lf 12416524455)) (node (lf 117661167575174) (lf 1130531059214909452) (lf 117661167575174) (lf 117661167575174)) (node (lf 1594336947366314084) (lf 1153040261258936332) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 14161191059) (lf 3162451) (lf 14161191059) (lf 14161191059)) (node (lf 1433773) (lf 94569274638376) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898083468) (lf 1130537656955863062) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1049465172316979368) (lf 7674584207470803320854) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488007) (lf 3473791) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669463) (lf 9372080991117006307372) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 1153012774474874918) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724936101521842143284) (lf 1071965570347876384) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 8191210140077751713934) (lf 123155503644696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 139650191573046) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 138005085618292) (lf 1663131) (lf 1663131)) (node (lf 141304358953199) (lf 972885282792177702) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13624270987) (lf 3359023) (lf 9445777915210640457808) (lf 13624270987)) (node (lf 15771984011) (lf 92369580261406) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 891797947900542990) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 1044953870336065550) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371656237060) (lf 3318163) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987412517) (lf 112161460944936) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 14496784416) (lf 5436448841) (lf 5436448841)) (node (lf 68726792429645) (lf 1044953870872936470) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 2214797333) (lf 6641539518842936737816) (lf 2214797333) (lf 2214797333)) (node (lf 31339772813337) (lf 9298077843139431333934) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 1130537659237564472) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260727) (lf 1071984262045827104) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10773348923201055662084) (lf 6641584557038233780252) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1040447) (lf 9298113888429124780108) (lf 1040447) (lf 1040447)) (node (lf 15101304989) (lf 1099008061853302892) (lf 15101304989) (lf 15101304989)) (node (lf 141304291885280) (lf 9445831935316424818726) (lf 141304291885280) (lf 141304291885280)))))))
set_option maxRecDepth 524288 in
private def p38527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf541eb8b2ea4733ce40b7c1811d3905ae0b7801302d548de91b8f1704a63cea91bc25704b23c3291ac031042548ce1fe8615233148c61c589b6a45f036c09047798bf2168c32747738ef219943b9471f802a026c86d471b8e3e198c38d522d87760ecc3fc87ea90fb24b443e522b8c9e18943fe8654a4531a7c367522784e20b02912c6970435488e2a085e0a4431a4c3b841dd87720ecc31381dca43f0d641a983d0a43b06ac534521b881e104c1215219881a0db290bc0db02d1431e16087a9218d4856456891ea427009414581fea423036c093520f823a0cc2903c7ad0f561ffa3d0c3d10e9e0bda3cec79d0cd21e82876c1a321da1782084c109240d483635f82428caf17e42fd84508cab195c2e28654a417258c455c3b1117622aa904c34d12ba225e4a18896a40f18142125205894a1782901c79b0f320dac2c8520186be16420e0c1a1038147fe313864e8a3314643a951fd922e24c64a38930a3f70c4409051f98fbe1cc28fbc277002d47d63ef8802a3e701ec25251f1868208928f7c2b30e691f8e16887e30e6547b6226800d094947ae0278456926724ac49951e985da0f428f3c0370245479635d866ca3c705e41a3806523c308948efc739103d477607185790a41476e0ff91d980d2218e43191d7928e20828eac7391229474e03488c7128a207a8e8c94f11cf250c47351cf8cda1ebc3a685e0a39b122c36c51cb8d5e1b6a8e4c5a31009471e1fd841ea38b240c31c51c3928a231a8e0c5cd0bbe135a8dfc34115d93a360bf817903063a3264ec17f02f232728dec6af0db146ee1a38988a3671ebc8d951b98cea11cc21951b78e6a09d41e851b5852e0f428d9c7490bc146c618186770052080244ec38d10da251444e51af8ed61f2a8d6c0db024546ae20b84130e6d12f624d85e7097946a631684170fd5434620790d0a333466431c51a78c0210dc26b51a58f5a18a43ca87e8a347066c2018133039946860cd84070172073a8b5c3fb22d5467e3b387610cd946761f287010f71466e31d91998846465e4838909116d076e0d181daa32b1ba409551938bca18d261ac571102e215a619cc350fe630ca3e6c6070f9904ae3d587cb0f9a1d1c346866c824b0494007812aa32300dc225480d80122034405518f8dde12928c4c0592311463631d87db2317255c4804845928621128c4c58d0d7a11928c3c4150fd946163448448a3070d6c1318240a30319dc0ff517f84be45f61ad8240a2f710443f3454f8afe118a29fc53f0a9e17828bcc6b504c208fa8bbc36b229d45d63c3865b0d9d45ce1af879ea2e30bd41e8516f85da0dba8b6c037024d45ae1ed8422913f454444f5169802a05a28b3c7d3187145964a28914a2c7036c0b647ed8f5a1fb2450c92b1141458601c8016a2bf145c2f0515d862e0c9c1e8515b8d1e13442285159a2ae1b3a49ac947106924a64a289289027204c49a4c93992a324c2f05157a2a2245a8aac697007211328a9c8ff118545464a38862a29f1d1c3cf514d8b02120422f514b890645263598460a28f1604240846290d700d41958126902b20544354083834e020a8a2c2c905860f42889d10d0869214e8898852a28700540b85131a262214a8a0c4f9227f206442c50cb8d221c6246dd0cb11b544f63748730a2771eb412186bb0d7e1fb289cc6c108c144de35f8240a26b036c0b345078a0e193a899c3ef037d44c64ac89008237046c0848016a25f041408a8016837f18140df512d8c02155a895c6c108c944a63608242a24f145c2ae482d927620b246bc95911ad20de4958836924724ec49151258e8e1dba891c5fb09ad44862fe83ed223f1eac3e6511d928e22fa88dc6c104814466491893b118123b64ac88eca22f212448148199032236a43dc94d10f544564a58902a22725644a448f1921223c240bc81711dd442e0d0910aa223230c47f8868909f1824427488f911e250c42550b78cbe42dc45e510b8c16442a3f3c7ad0fcd443e367910d917e251c48b510b87e60702884c6e90e2d441e4478943129d441635886d8a2071a1c3b886690db11b8e330879a8dc31b8433086e2a20319a43358730a1ff198433187309037206c4a950fd823e110c2af50fb86ee43e61e282daa1ef21b44a288bca1eb1eac1f887130f9d43563d390d4a1b30fe486c50f3a1be1082878c8b11093253442450efa1be107a876c0e303b543ae458888d929a2232874c5130ae1439e3aa8558a1cb0bb4871c27507d20f42870c1990bee06c286fc94b116143761f5810f0849436e0e081bd07d6049a86cc2e90699435e1c98192a1ab17dc3db50d3822e0652868c1a302a2076a867c6870db14336349844e921b218439cc94510d91cde39b86670e7122e64b1841f103b207445c4887903a221a404c809121a197a863d0c70fb5432e496895ea1930e4c0aa8192a18f257c441c92d1105431620a87fc90ff256443f50c381b6005a860c1a303b942fe28b8558929725344a550bd915e42ee4ac8852a173258442dc90910b5255e4ac8956a16f251448650b5884642ce4ab8959115d213e0d080ad07de070240dc81b109d06fe0d08111037d109e33586670346076c0a981510f3d10960d081be8747109c1d18424a16306642f583d903e206c2857c19b0c2a0ff40e650ad893e135231fc501180d18f631f85b50c7942ae1c183f90849) (ReplayFast.packedGroup 6 0x34a469282e507420a9c14b82ed07a20d5c96851c98f7a47243b7529f8d0a01c28c1c685048a4a9a409c813118524de4a2893680c301847db49278d6611fc34486de8fc7475c0334071848a1b6a030d2b91f6a0114122929f1f4a460c7cc80710d621f8c0b9806125aa249c7db52d582e60e7a8b3c7b51879249e7dd86af1f7a1ab419c8927119223344a388ff117e21d411382bb1cee4b6c7d884330972032472149278d5e1ac433386690d5a115c2b092db1f623ef47e092671dbe0ce44938fc322f6459a493c6e10dce1ab496e88c3117e23fc4a3892710ea4b541138e43056612e417282830e054b766948d251a4e10cc2d186430c92129c25c91dd0bc247cc72152db89161b82969c7d317ed1f8e7db86fd9f8201149588067105222b446792671dbe062c4f04071848a3edc7dd807102e60e7c7dd807102e64ac48c18f990d5a011419c92d31f821b6c33186890d0e3ec47df873f0dfa230c47f891110ea197c11386e70fc51bf67e08fbf0e7e0ce47cc86ad1f7610cc21a84b90a5a390c75586fd0cbe243c4a3886f25aa089c3f1d1ef1f791bf67dd8d291a4a1b9c37e86f91f7a1f8c61b8b5507e21f223f1c02f0fc60e84176831d06ee0f4406d8079002d4b6675592d782fe3c4a96ac6ad10de089c15d80c91ced4b4e1af92d1a4e63b7a038d2b123063e64356804500ce20844148827103e208c4a388ad11fe251449d890f117e202c46788751076217c22b856100e204ec3cf8fc124ce4b3e76f818b073d04ee33286da80e30ce411382b300e23b7c1af8fc10db6198c34387351f7e3ef439f86e70cbd01c62b0807101a6035409d8eab031a4a8469385b10c5e122c7d884330972390c0178123035207d47895183808a1ad48c182411dbe0d747e09267118e251440f8fb7008a4ac49398066a53f3ed4122824d1f321ad494f823e89573ee495f84aaa59b1ba47de52cb84d61b6a8f8c04300df1aac8f8406d8dd21c62000c06d000201ba964c47f0db14b1e1ae82408e4b008421a44ab9f7212ac3928f98a58b1ba439a47259f6a4b0c39252b3830e458a392c6ad008a01a44108829104e251c45688ff121e233c43a84571a46088c15992c51f821e0432f86e50e4a4aca962c6ad04460acc96244ab9f7212ac35a868525454b1635892a90cd61cf432f87250e6a3ef2961d2b11f6d4a069408714a5831d1c3de876e89573ee425592bfa5723eda95ec84910a94aee13e83d0a3af475c45f52b98d66121423044ab9f763ee47da84ab1f6d349e2d785b30a46122c693529fa53e4ade16592b59f7a13d473b52af806e4aba952c6b52547098436d4d238d5a0892586c6b5230512ae02292b100d220a445688cf254a3e642558fc124ce3b7c69186b523063e949568b0ca543148c2a58d27886a3ec2586c26115f226442d48151161a3c4c0f58a809a474a949508f9889574a947cc84ab0d4a4a7c7de44ab808a4ac40348829115a4a947cc92a31dbe233c950835d1f4a05f44108947117e349c69184570ad215941308af91322122c2d385a91f622c1458684330bca12ac2e188f5129a240c31a841b0c6d01c60a08009038a01c405a80c71ced4a8635a92a0a5471ad495152a5808a4ac403492a525694ac600c8021003a4ac295acfc10d5a20844148827128e22b447f890f119e21d422b822504461e04159865f0dca1b9c959cfbd25571abc39a52a58d5a01149558edf2566209c95288ff067221d411252b380da01a40ba801900424ac67558fb10a961a24957c48b089d47860be833f23c201b2955c0450b064aac0c5835f02da036c755801d254a01a2955c6ad008a3e949558339044a21b44a2881f00da4ab60c18f12a5573e942c192ab02e606040b680db1d554aae022806d254b1ac495252a98d5a089422b83390ac21e7a952c6ad104220a44138947115a23fc48788cf10ea115c111856105664a92953c6b10db54a963cf866b0e7a1cd432f86e71f794a8e1b592a184c2090294fc2cd22f14a7620b929b8c5a076a94cc73f0f0d49be9378876a52f0cfc183889d249d4a5600586932527152422752918a96048a947c2a5052a0f42946d11d11914a2e2a68323024d492e0bd833f049e05049258224a51323fc43a52878ce21b3a419c57d0af315e42f041d581b6152c0938311235a06dc0dc80571f3201647da86ad00a239dc0088d291a4a071405280a308a2199433191dd03aa0f4414082b3106507560088d291a4a0754902528589ea3ef2941c717250319ac3b7527f860e03f293ec69d04b21e1c1c6873d24f70be43ba513980b644e293cc59b24ef145c2c95269809a11a42b5926724d2051293ac041028a000c035527382f23c4a938c347249d49be456891f0d9549b6233847d0d9e19d47d8526b803e006c7215269a492232a933c6a90ad6115a932d229008a2474035837591fe209a1b9c373077a0dd2931c047038e050a930c6870dbd497e3b782f10ee549768ea86d09067088c05d8871127620ca92dc58108c54966007800b02cd495e0058168a4ab093411191df00d5494e33482cb24a3014c11f524f8d42012c112524d81aa05dc19f8225028a492e4399249925620fa923c05508c10cde104811f06670cdc1da8332a48b17e4921c6230c9d446e02d911aa483054c3158592a47f04443028558a47b15fc22e523b89121a2436c4b2f87b6)) (q (ReplayFast.packedGroup 6 0x14b43ae489d849a0d0444e806ea2e749fc8b94831928a20c293fcfb900c222fe23388bea4c301cc05d51f583164b828f0c015018d45ce7db8fb500c23ee42358fb1107245ca8e6c5490b6120e63448838a2e73ed44528f991f723e9412692b1009e3aac0c091730d623f047e1806ea2e73ed47dc806108d63ec434490db88ce1b627e1c86d128a207c0324d27800e0502452cfb900c2119c13086e09073152c957454f92b222941d840f98686152407c8fbf10721cfc45689410f0d03e6291854b0a923aac7df80d524fd01867dc806101f2153c7db8485117f09ac370454f80b2016c01e8f991f4a3b7c11586ab0d4e3f047de854f1f6d1e2635987888a9f1acc69484850afe1b6433286870d0a1e643cf8fbf1f7610443ef836d1f860ed43da87c917e908ae12691e081f33ee4030822b1f6a153c07c826b117e0144789817f1d56349c1cf4e438cce1b6a693c35706a209ac73b8d291a4a0e8418e83d109ea3ef435782c70de21cd24d3d28f01a122fe07c80511cee153c4d38f99045600f47db8fb52562019c95886ad1a5220844148947115a22fc46784f508ae3ef42b086af04d61b6c370866f0cca198c344868521fe349c39a8fb11f76189416892dd22e61fa207ccedf24e603e2405c6ad1052209c45688ff119e21d422b81371a4503e67db8e431e264ac44d3805d1dbe153c7da8f990d5a00f400580131a4a019c4108829128e22b445f8835119e499c22b8fc10ac203e4755880b024616bc2ff80c921b503e635880f89c8709ac11549b58e8e1e622a7c22b0a9e062c7db454f9f6a269c115803d00ba3edc0b992b100ce06347558f131dbe05cc4108829128e22b441a88cf24ce3f04358826b01f3035495880c91c8606ac07c86db0d121a1c2a78fb0934f08ac01e805700a6269c7db80571dbe49cc11592b100ae3b7c1318fb5007a019c41488ad119e499c7e0835d073d269e73b8edf04c61ad47da89a7257d050e00e80d50286019a4d3c17304c61ad4958818d1d56035403381430ac215ac7e0835d027704ec3cf422b9f6a4a147db8fa5007a08ac02b80511f3239dc95892ad0d5a09348e6422ba5623e9401e8edf134e08ac7cc49a782fa4bd2115cfa51dbe05f4958803d0016004c0298e771e26071c03388211052208c1158947115a24ec45f88cf10be202c93384f502463f047de81a903ea106c31791f51f8520ee342806c901712ac950422b9d5603540298e770d6a3e9401e88211052207c4a388ad128a22fc4058835119e20ec9338fc10456122c7d881430ac24be4291843501fa0c1c337867b1f7e3eec3a384f5259a19b20a1c81f128a20ec41089471016050c05a800884573aac06a80531cee1ad401e89b5001249843a3822d04561e7c4d385610166050a942cfb5007a4a1402b80511f323e9473b8fb70d5a09340b992b1239b495403582b3057620a44138fbd115a23fc8e686af119e21d47e092a925db19ac39a52859f6a00f47d28edf25e63e640298e770d6a4bc494280531cee1ad411984f525d94a1611e82cd25094be675592f91f7e4bf633f92fb8a5a10d297cc6870e8e1dd43b7879f05da0fb419652f78f6a2fd297ac24d00d6477c49f52f3849a1ab48f052f18326091476f81731f4a00f4958806b104e23fc43a893f04c23e6249fc33f1a45157e037873f0f0e24fc43b455b8ab6171c2af49b59d563e947df8333060e26d2977c60503794bb67de92eb8db64ba63318734a5cf251441d52e5867e0892971c4d308a1460e01991828957152c2a684ab1f614b862c1835f02d54b7e19192d58a9a1dd2968c35f073d4b3e18e831107a14b263738702a16f1b9c85b52bf8db61b84344848ea57315843ce52a381aa051294fc6b3090a496a944c2cb22f147261a392671a4646d694488cca307134c22647898d124b2237ec5850bc1153e2968fbe86d31ac4242854e80c33ee40308369048a19bc8c192b906d24a8c7cc82451f6a4afc94f86690cce1abc7db8fbd048a09347d292bf0dc23f04021866f0cb64ac42458fb10cfe3efc8e48fc30fa61bf48da8fbd1f823f0c3e98789259d1bf633f8fbf0cb619646948d2506721e2476f835106ae4b44113886f128e22fc37e83d109ea39dc965c2c525954b466948d2505660aec73b92cb07a20a9c17252cb852e4b0e03e8280a57f3eec33d8fb125b63eda95cc369048a19bc95352a386d2091433786b50dbe4a8c7d8867b253e3eea951c48b1f6d47360218341044a21b44a2881f258601a2255c67f1f7d0da695f84aa86c70d8c1b483d08dfb19bc3e287710ede0fa4291871b094e10c2255cfb5008a12ac35a86b11f323f047db92b100d2209c47f88751a460d047d2826b161d12ae7da86fd1f6e3f04022866f256201a441388ff10ea12ac7cc8d230682473237ec6fd1f6947369658fa48dfb3edc022866f256201a44148827115a23fc467887509563e6495487471f7e19fc8e68fb0895719bc95140619f7212ac0308685048a1bf48c1c6b30db524fe45689408dfb01848c18fb5253e199c35a8f991f6e09141268fa5127e1bf28dac347259d1bf696a86fc927f1b842458fb125623f0435480450d0a34a469283390dfa4ae4159840d044e21bc43b8947115a22fc467843324ce129c76f871906a20a9c8da490f928e243c32f47898d52499c2b588cd0f1223fc49f52b982e6) (q (ReplayFast.packedGroup 6 0x3ec40a18fbd1f81050e03080f904a23e640298e7702ea11c42b581429f7b018407c82511f3209647d2824525693ec60ba801d00c23ed423880f904a23e6412c8fa5048a4b1c7e0926703ab231c4a2881f00cd03e603081d508ce11c47da8fb701f200f402180411f323b7c360925a81f301840ea84771f623edc2388fb508ce03e47e1854b006e113c33786610d263efc22e85610afe16047e08edf0d3a3ef439f8787127a24ac48d86ca9f8701840ea8fb708e23ed423388411d56007407c806103aa3edc2388fb508ce3b7c06a81751f8615842bf8fc11f7a051441f892b10e6493c89c8f989f8701840ea8fb708e23ed423388431f8244ac02d8f991f8649c2895c06103aa11c47da894188ce117a421c6bd247903e603081d508ee3ec47db84711f6a119c07c854b006e113c33088431dbe228e2c092fe908701840ea84771f623edc07c854b08ce00dc22786931f7e19842388fb51f4a210c2b0857f1f820d0c2af92a11f31210e7d2817d00c2075423b8fb11f6e03e42a58467006e113c33084711f6a118c02a805b1cee3e6435091c910da2514789881f038e0194001924a81f30754233806108e23ed47db80f91083160497c40f99f4a3aac0c0801d03aa018423b8fb108e23ed47db8edf01aa44ac2b0857f1f821a741a180f9028a210c42088ad11fe250445187870e7e3efc349927ca2570754233806108e23ed47d28eab030211dc7d88fb71dbe4bd436284630d7a1b047e0837304da0d0c0c7898891cb253447241d583aa3eda7dcc25f25c129f6878841c9017202c4364827923a23fc4138000919f46cc2f080e30a41154602d912a8957154491141d580c2075425585610afe16047e08edf14fa3e947de88cf115a20a44218fb89f7b0ce41a38f9904be446a7dcd27324e929f61a1817d119e22b498048cf8d3a45d2255c1d51f7a12ac02192f104be3e62255cfbd03aa01844678edf1f7229f47e0869d09564aba48fc2bb044512ae02c818b00c24acc19c835b1f32089443b88ad123e1b3c93684ab0b6129f67dc81d5119e3b7c02c8fbd06be29f40004fb983aa233c76f80591f7a062c0308829104e3ee445688ff1f32247c43a86a1044a0ce40b6800f0d9e49b433786730cea3efc9498fb0919f233c0ea80611052209c45688ff123e21d47dc8f990d4249c49278fc106721af48a78fbf22ff19cc3674fb9905222b448f8fbd03aa018402d86c104be118c88d835d1f713ef67d292ad03aa01844148fbd115a00f40218041007e247c7cc8edf1cee1b041658463260a3ee27dec1d500c220a441388ad11fe247c43a917f00b23ef47e0869d00de49b47cc91f58d82118a7dec0610d7a4934936869b0d423ef48fa8f98a2ff209c47f8875105222b448f81d500c23b7c8e48f9900b61b048bf84631f733ee47e051c98d424b928bfd2f303ab01847da869f008a07542b08457119a231c47f8945123a207c91486730cea3efc7d88549256e49aa7ddc6ed2595202e4a2881f000107567da804510163b7c8bf8f9923924974984818b02d6000402280610d3e3eec73b926b257e24544a2886d044601a405b8019004200747d88eab03aa4aca95fc061259a48a47df86751f62152495bc03325c54976030869f0672497469151c9a61a3ed28bfcfb52612202c76f825f131b0d6c02b917f04761aec95b483584be0d6c1cf480b90163f047da9309008a4724933856b1f32231c12f8945103e49cc035898d003a0634755480b9f6a4c2402280610d3e202c1af88350d6e1e7c8a7866b1f7e19cc9148915128a21b48fa8f9923df47bc11151f5859a4c1241ad30906be3ef441a800109ea39dc7ddc05114fb4acc96c4835a6120d7c0c591f51f7a07144108829128e22b441a891f09ea39dc028816d25663c4c0698eab02fe29f2405cfb526123b7c9878f991016233e939800090170114030869f104220a4413880b128e22b447f8835119e247c43a8457249e0ce409e813f14fa1adc8a792bf245129f6984879d00c21a7c69486cd0cde19cc33886751f7e3eec7d8874725be152475592c10eea46a400e82f901ee4c444bd8a770b523c4c0f88a7ca6230e544c1530f9f6a097c95ac35d0d7e090411e805325694c36030869f260f20a44569306a6171f7c3cc53099f4a4c244568829255b4ab4000526ba4d601a2984c0610d3e4c1e48f86d0a60b015c1b5920ca6070b2c95ac2cd25694b8e030869f24524a1c33792e31f7545d648f894122e94c06414884324e94bce35e92f2a5ff016423152f980b2117a97ac06100b64a547cc92971f7d4bce02d84649287170c477c8ef128623da978c04300823e6476f92e186b6446a96ec07b0bc14b5e02a8464a59b19cc91452c78d7e4b1a95fc6731f7d47e637491f8a5631bac2f052af9d56007496b806aa42b1ed461b4fb98d3a49b2452c829242a1b3237ec2450dc1162e2c586fc80c33ee40308467114a1b82954c46708c14a7e02c929e914b3ee413588a4a49b01642c68462a2e7012c92650db8c021562452c8a51f323e94126804322e63ee495480591dbe436c3448fb100424abc7e086ab23c63c4a957c0611f723edc8b986b308ce48f286dd1731f721acc86d80608abf093402186ab0abd4aa68b9806108ce45247dc52a180b6118249cc6a30dce1e1c4878938a50b0604183889c9243251c490527f8cfe) (ReplayFast.packedGroup 6 0x84a99cd2631f114cde2669082a66b1ad43458e77848208fc10c8e77042d482e34b82188faf482c3eb53338d2e085a998c2a1042d4cae995906ea65f454448b86caa65b00b4100532b89d2420a994d15104014c9e274906ea64b45cc7824867906e219a991c10f07d64c863048424a63f19dc3674fc38d42094411148959042207c8a88739040207fc111822507ba0bf413884010762137e44a834c89b313642e484de97d71f7c5f5495981b63f0a16cc2d912b148ce9199202a63b103c1b8414181aa05dc0a051778d7e45da98dc3d1053b0a74376930aa63318e44448902a62f036c8b6531585da0cb248dc6bf047d23d63c388f512354c4e17a8518a62309f4336530f8aa61142986c6670e294c2e03c8280a613148c2d751018d6e4402981d0ff23954c0635792f4a5ff12cc8dc52f58d0a1b6a979c41107a14bc63478714a5df212485852e3876e070296cc6710d914b361a8816ca597012c46352c1922e1b2295fc6b908c94ade20b92b58c5a4302957c3391f6d4ab608580e4a407009c90152978a96113a949c3b306ed4a362e88652a5171ac436f5289838e2602942c2ef01c926d635889b4a5074a3422b527d8c0249ce2ab926d8bae135a935c5fb09ae49962e8864ea4bb237446046d38da61964368525b8c4e076292ac9150d9149362a990cca49718b40ef52458942020a004d249001143ee20690faa47b12d42195233a21a48b2889d22d0cea00ac889522d8cea1b328dad1b51a45480e25a91b8a3f71a3c22651e387660dba8d7c093002d4406880879897d744045f5519d8c4e430287ec5ff07d6070286cc5ff03793efe16689598d7608fa4a6c8370011251e0f88972928b1acc23140b38166203249fc6bf240524f602091e29277097c7df492d80864952495c47124c9244e0f59232907f1a8441f489d80862272488c18d2515157e1a0855e9213010c9424907809e24fa47fc0dd23f505be0c1816e91fb1e9c8ce48f98f5646ba25ec501097923de30090fc836306640d841cb8336072a0e7c19b039d1eee3d387ba836706640d941b5833206d20d6c199035906be0cc81ae91770dec86c41d1833607420e6c19b03991f5e3d487d68fbb1ea43ee47d98f521f623eac7a90fa91ede3d387b68f731e9c3dc47db8f521f6a42ec8bb10b9214645d885091d3242448348d5921223a2456c90911a920a64568828901f23fc407481191fe2042466c8ff1199234e49688d29113253444443b1929a0ec2468c94d11a1229e4ac88a69127256444948f5925624f246ec93b11b9217e49d885e9057251c4154515928a1452175c94505d5201e4a288068cbf244c32f48f39222197a2e1c8fd0b85238647b85c291bf23e42e148a791e6170a444c8f50b85145646f8514901f238428a43b1914e0ec2175c88905d500264078008900f201c004481190220022911c7bd0d1a4a0a90bc66b0e2d484e0d092eea3ab1ae422e51c98bfe47fa8d9c5972489348e0278d228a331ebc28c51b18cfa484a8d4c62524591f363d587cca343187c8d051a584aa46c28a6c0592299451e02c914681cb069407247538f5e1d4a3f2c7ad0fc91fa63d687e88fd71eb43f550af83d642ba0ddc1a1037506f60d081bc838706840e146f58f621bd23e5c7ab0f951f263d587c88f8f1eac3e341d9834607620efc1a303bd075e0d181d68f9f1eac3e750d587ce435207cc05701f1463635e924c961b015c586518380a64a228bac411234945963d691a8a253016c89450f58c0e43d28a7c4cd089944de1e283bf06dd44ae28b858ea1cb052400b4fc3a42e3f0605e80169f6f1a840a1822491f70c641e848a98b860ec445488fa9f6b1af42304fa58ac2117a7ccc6b908c13c4e37487149dbf115c4e2c9c5119921b634f886d22ca48a2755c68f230539de20690e4915324244544877915a21da463c24f239121b643688c7044a115c19c856102d934a625084da9a4b0d3c1e84beb8d6e4c2a461c8c3138b23fc48e86c8931b184c8c648ef849e4a5a465c5c311de15c241fc24f00de050e8ea86ce81f30dac89b406180c203e412282591f4a050c02292f11f69050e07c824500c209647d282511f32050c02d92e11dbe1b0411f82cb1cee446c1aa8d251e26075c0e38ace828701847da80f904a23e6412c8fa5048a050c4c68ede828749cc0308fb50d3e11c40a1856108ae232c495883f118e251440f80f904a23e644e280531cee019c0018bea938b01847da869f08e2050c2b08457119624ac41f80f904a23e641228d290006051419c89c49a533ed4030869f08e2050c2b081d583aa115a5f5d2631e25050e0308fb501f209447cc82591f4a09144c68142938b4c0c11d41439f6e3b7c93980611dbe050c75580f904b23e945f5818d00263ed41288f99048a34a469289c50a9645b4188831d228a3ef47e0856b13b53ef61ae8fb18d7e08f24e2c06101f209647d28edf02863aac0c68fb508e21b1424889c51f7a15ac7e04beb9dbe01847da847101f209447cc82591f4a091436292c71f8215ac7d8849517d53ec69398fb09f7f090411f834f22893ec603080f904b23e940a18eab031a3ed4238824504a23e649638fc124ce232c495883f0ad61b1469289c50922152c01b8fb1047e08ec330833908a20514069801702461c7e304871e9f633ed403080f904a24c0c7cc41439f6a)))) (q (q (ReplayFast.packedGroup 6 0x91411f800b047a382470293cb2132096412b90231f9e0d541a7935aa79709149bed1cb12814a864a082cd0d764a8484c826123964dee9748940a6a3119c235937d0db94a864a086bb1d0e4dec9a8846708e24a848375351807e4c1c73093511f9e007c034535192820b3435d8e091c0a096c1508031047e085c9a880570d2e408c782905102fa4f1e010806aa6f7250416686bb1c1238149bd8fcf04b608fc11e800b0e6e1cd420886630de2085c10c829f23d14dee4a082cd0d7619dc00f882122a2080417c937b20464d4c85191a51d9a250496ac7350cd6198c96a9092a78b0dd448e847124514efe33586630ee94dee4109151003e46041418941059a097c1725335803601a2992c8a5260f006c01f8068a467036c18f812692834c1c4a0509f84ba4b824a0d3bf1e0a25049bd8e61213e4c9484c869b266a4f1401e8043008a3fec83793c7210648cc82890932793160423e91f4a78f1b048a39092a78b25049bd8e6100364cd403453bf92824dec730801b266a01049df93079282427c99290990d364cd498353c384ca0c8410c53c18072113a9dfd35500d54ef648e93bb86ea01a29dcc01b0d364ed6452806892834c9484c93b91e0a4ed47e7867712814ed69dc8f0500824dec7308467264a426423c908308e241bc849847720a2006c99a8e091c0a1a5c8aa80390982132422793b30a963b340ba806508be207c39c93b4a7734c9484c8479210611c4837914d212525069bd8e6100364cd40208941276f4d5403251ed898213249d94941a64a426423b9051212611c483784792106119c9bd8e6100364cd47048e051042207c8a8873904024ed44a093b72766130423086610cce47b29dbc4c90a8a11248c886931d9a0c2485153b5a64a426484f805b00aa4ed24a0d325213211c44a0906ea76b3fec9d78e86a76715ec2ba85e090cf219c10053b1914a01aa9d7c2bb1f854eb60ba806aa757152c8c853a984ca4e9e9c19022a74b1a2424493a0a74700dc92653a18066453a9cfc435086617b4289939d897e234c46f5395a47a414246ec8dd10454e26134868b26bf0c7c10c5353860a4e72992d335213e4e1c9bd8e6100364d7c135826120463fec353935308ce4c9474382bb044621d41ba806509ea05f48378f0526bb01648a4532588ce4d748378055128a4dcc2b0908308ea41448498839253e4c94766535d88de4e529a9d09f26be09847fd937b1cc24e1c99a938921064d4c9ae53998d0610ca9b9c6b326e54d4e353801b26a54e2684f935f04c23fec1338fcf26f6398400d933527324ddc2739388a73b1a04100535f8dc24d7c7e7939d2733119c9bd8e6100364e1c99a909f00d2208488e923d2732414291ec68324794d7e84f939b0d6641bc273935f21054e76841848320de4d7e9af909ea7371a2c36d539988fe139c837539789121b729cac0cd21054e4e24f86f4a7231acc36e538f85da0dc29c6c8c5105201a29c5c01b00c94e268378e870d66491a44fc89f07194e1e021803f1ff6460c743486790ce03f29bdc0cf26f54e163538222a707060c7c453818d121b7e24586dea6f7420c84f84eb26f54dfe02d893aa6fb1a24828537b81923a1a9bbc6a700864d4e15d806923be088a99ad09f26a64cd29b0c68b0dbd4d4e9a9909900164d84837937709ce420a9bcc17f1f114dde9b0935f20dd4dd624686e0a6e7120c92353718d66121436f536d82ea3c149b2d29f21254d869b39148a6a7006400582571f9e00e401a90511d9a4d4c9b0906ea6a719d423b82571f9e096481182511ff609147048e0526ca4b843608e871e0a24ec01f8175053e0c6c033821510421a5488e92fba5f6428a99ac245213e382470293531cc24cd49b88fcf26e64264128825908e23fec811936d20dd4dce12284670dc14dc62338257049242647fd86b526ae41bc02d9148a6af11bc2359083267748ec8285335a6764d5c84c93351f9e09241298ffb20462c349aa8f04a66b09147048e050d16086410b83e926de3c1499a8ffb049a408c1499370a66b015c99a5371a6de3c140b98e091c0a0c3c1e88357073d4dbe0be817520460c7c7665357848a3824702825104b2095c7fd90231f9e4da402d805326ad4da69b5893b0cc2086410b830f052645141e8835504754cee00d82451c1238149b0906f26d23a1c01f8067104220ac99d909904a2096412b8ffb20463f3c9b6c05b0d8224ec9b5c29f0636084a99dc07326d63f3c1248ffb00b613ac99d536b8d66006c122868b042e0a0c04784a726d6414425a908309061b729b5c47f08994da612293652132460c7fd82491f9e1a2c35986df26cf1214849536580aa09141288ffb05964d8e360823ea6c3139c841935f89ea4d760668e86a6b7086410b831b26b30a4c1e85353a6a63f3c1248ffb04ae42648c18e87213e033c2759082a6af41bc27a8e86a6ab05e47c45353848a4d5c81193531ff609449aa5357848a09649aad09905424cfa9a9c2451c1238149a8c2ab0542085c91a86610cc60c3c49d9145002208f4140835507a10aae18d82aaa69f443c219534d80560c0c10052e580964b929a5c69504314ca69948916a6930bb42068370a68f17142c95345814e13629a1c117217d4d060a680e4a67f1a2c10b4d27808e20c49738d2701754cf62e7864e902b231440a8200a677452c84142ab8556) (ReplayFast.packedGroup 6 0x1ce407e82230a5609cc27082c1110e170a2b2c0b700aa41bc1a7909908e2250416c8ffb0d5a01447828043028e02c43908e031c0e13f474388751a460004410881f2386115c84985690aca04f409f849d20a2121c0608a76893b447402180210cea203421a8433093a17b427d881911bd3a1e0a3837500d6008400d909320a2398473bc697090e4e824c0c941016e0b647fd86ad1e0a010c1159022869f1a2c9be4147816e250412282d91ff609240a38fce85b3014c16c4147848a25041288141a1321a2c8e540b7869e3fec05b8141049239dc01a8fce828302dc0a38141031a424a44ac6a10d9d05069268e87007e0504828802100d20dd448e8895130248b484c4981869e3fec743803f249a0504828802100d2207c39c8895044a0ce40a3882122a202dc9ea826b1f9e0e7434182f9040122560a3924d1d0e00fc0a09051004201a44109151016e0d3c7fd86590d4242649ea8fcf04020be444a826b073922560a0905100424934743803f00d2051c1a78ffb0d42426434c881f0e720ce411082b304d64dec36d4147a49a3a1c01f814120a20084034881f0e720d3c7fd814706720dcc1128d231129051e4c0814723564d948609365016e036c9268e87007e0504828802100d2207c39c834f1ff62504316862b02da016483786ad2513088c1598736a35702dc99c8147a0464934743803f028241440108069103e4b9c39c834f1ff63c14483833f0456231c83786992132051c811834f1ff63c1419f817d13023a1c7c481d725112606811924d1d0e00fc0a09051004201a440f8739069e3fec4a0933b1f12060c9db91ab1e0a0cfc0e3822113020acc9e051aba76e4cec4a091ab26c94f0620b8736a76f250420684110e6d4cee811924d1d0e00fc0a09051004201a440f92e70e720d3c7fd933b1e0a241c19f822b118e41bc34c9099028f3e240b981c70326051c24293978ac211729c4c66b0ee94d9605b80db249a3a1c01f814120a20084034881f23860d3c7fd816702d601642b0906f0d5a115a99dc0b726730624849524d92820504828847721321abc235906f08ce11d4841845d0ac2424c94f8f05069e3fec743803f249a207c9738f8902f2071c0a3833f20464cde1359374a49b0504828846b20de424c23b9099253e3c140108e87007e4eda0a0c0b7069e3fec743803f1c06381c01b81411cc239dc84988390a9642649268fcf003e0ae4034846708f24cdc8c842b98cee007c350803f1042207c8a88739230208047e1822505d20f7415a82b92657153c43c8290a49b02dc01b90930a9605047308e870d2e4f2c94b84cd265539de05b834f1ff6092412682511f9e408c9c490988283424c0a09099016e00dc73b924d214619cc1a78ffb0d4209447438073007e25042a5844f089619843318697094e3f3c99c886f23dd4ce600d882b22a202349a982010352408c17c818d024939de1a78ffb028242643508e8704a2119c983881f0e7200fc1128375123a4ce473b9022a5db19a49765339869e3fec3508251016e00dc19f8f050d9e036c33786770ce63f3c851832b0aa6086c9e5884f025139de1a78ffb1d0e050484c86a104a24c1c1ba891d2671050605b8839212502de1a78ffb1d0e00fc766801d016e408c126818100ca02cc78281410d5a2256350906f26ca42620a0ce87007e0d3c7fd8ecd003a02dc811824d030201940598f05104224d40a09099112a414473b908309d24d9483753278062085a73bc9410d5e060400e80cf1f1239840d58e7721461a1c36c848d212539de296830701fd2256766834f1ff6007474380b72046093401f818100ca207c39c82250282426444a8fcf0d122504357933b264d225634489410d5e099c44a86dd1cee420a0a0ce871d9a02dc811834f1ff6093401f801d0302019440f8739044a20848a891a51f9e05048288895210611e49b6c375123a1b4a44ac6970072007401f818100ca208449a882b019e3e2473081ab00e60234253845106f622520a0c34f1ff602dc811824d1d9a0074743803f030201941ba891d26d902ce40f92e70e72208419f80d5044202cc0a0536d88ee48b299dc82122a200744a08303234a080484c86830d5e4cea44ac52301fd02de7669093016e42641a78ffb0d42094400e8e87007e22540348375123a48b482893398d9e19bc33b86731f9e428c01c93c2917f1a5c9e04895803a00fc4a0846708f211c4841906f0d72451c22e8f050ac203540ba8065103e4b9c99c40b7912a4db4837834f1ff64f647e7824912821abc00e8e87007e09ac9ab80b700d122561a78ffb27b23f3c124801d1d0e00fc44a88bf00d5225613580b79282207c39c8821069e3fec9ec8fcf04921abc1bc801d1d0e00fc7018e0727b641bc35684e90446420c15980b70e6a203433180d5272e22543419050a7b7424c24286e0a7b32504345826923954f5e4318200a7ab00d49c4474b8e960bda993d0830db239de23f93269a4f071c69340eb8d2e00e473b408ba23a006c97d882b042a086414180390116414433a843501d6203297dc66f0d2e1a5497d9050a2fb015c8be53d3806a1a54195821893bb14044ee53d18066112a94bc47d252d4f3e00e93cd830224aa9e5c6970072114203dc07b231d4a8634f8471003e19dc9da434f869e4a829adc6f105010d3e4a082cd0d764ba44a082cd0d76)) (q (ReplayFast.packedGroup 6 0xd2e10f834aa3b3028c0dd51ab8c46167c328515d893613ea89fd26509b5441e08b8330a187254c851c8e90c69426689f84faa127189c8684e078826381a841c6bd08b9236e30e849b11b541be39487daa0a31e14612502381de06c27fdc6670db13f3e883830c91b71f6c46d84fa897f126c25f4f89823a1092782c70114d53b96394845520e514f629e85e09d9b187422a87850a2615b2743c7850fb13986174854e94ef188c53b4e0987ba17b404480f50369381e062919c9c0716942fc865094ef165c32849818d5e1b72469c8d3109925464788960915b22b44a949418d2a085249ac95111a612fa496c0a30381237e2ac8555118f00dc8fd489f8a9a1dca443c03504251b46096877b06e115a6546808913e9150e28686e0893b1a2c10a434f81722e3a144c5ff038109ce0208043008a3b920dcd353060a227a0a3c181269a218c00041418b8e150c46740b7805e04a40d081b90bc1001e4a080b7000e050424e80d320de051c35682611ff5051e44385690da2250405b849d01a641bc1448141000e051c05887211c06381c1a78821103e454439c81ff04020f748c1826b01923fec8118e611a46088c17d8285067a09ca443c8c71d9a15a424e86830d0241449d190a2869f221c3688141000e09ac1a79022918f001c0a088c704d6408a463c8870ad21b444a0849d051205040a38303030201ac4109151040219bc8de4887928202dc24e80d320de050435793568ad305042b4800690d70144861449d8282127424590928da30504003801f0ad3099c7e745658d5a088a24ec141000e1b5c23389410d5e051c05b905100420b4c135826720463f3c34187350cd60d3c410911d22a210d49a982010a4649ec851434f8512051c9c1806a85134e1c0a0c00702823f3c144804309390a26144906f069e398400d909912821ae405b80552552051c9b680688533037417b4289816e0a2400d82988a570dd448e917e89cb1534435449d84b63fea144d09908e205047e7828906ea247424e44e180a247840b8449d828e4264238869f0da10a260a3806b2752001a045c677003e208440f91510e7246041008fc307ba09c40454141a1320a248378471008a007c0a3834f1cc212747fd91d9028112760a38471000e097c811849d2706000224ec677028e4f121a7c0c9016d0a2605b829912821ae405b80552552007c0038147051221a41ba8001069e408c12f8ffb0907010c034434f816e01544a086b908ca05f484985811e090a264a080b705a6426435c8055255219dc00f8007028e080417c81411ff6097c81193530606428c96a8ecc8283426400f814723020a1414486770402250405b80b10e42380c703804301164eec43a408b8d42010c7e1834f0449001e0a380b7016225043908e031c0e0b647fd8043000e3f3c00f808b00d2208440f91510e720324730814121321a8433b91811f8608941008289050a0d3e174840104e505064a080b702820324730808b05b23fec0218147000e3f3c00f806910424474069848308fe4e548414299819239820a0d06f0282250405b82d91ff61ab404580071f9e007c021814701621c847018e0700d2208440f91510e7207fc1008d2304460f74174840104e209ce1d88881058105060038fcf0cee4264337937c81ef18943f4408b816e250423380d320de11c4045909881a701547cc408b92821abc9a84007928209cc00384671f3241bc23890990d5e4d82003c273128202dc16c8ffb0086051c003906f0d723e64232808b1d9a4f4c8519367213219cc849847d090216042d0859920a2420c782802101a622f446287391052493c463806b0672408c9b7839c81a700842c08f050d4225040218e091c0a480c2198e61094e01ec11593b3204606e418f8124811709cc003906f12821ae4232808b20a2034c9cd909881a700744a080b705b23fec02181470d4219d484985811e0a05d49d8408b84e6001c83789411f3211f48494007928205040a3834f01a6001c766803527a60c7c85182190ce61382003c0d3069e250405b82d91ff61ab40218147003a01ac410881f2386115c0038321214619cc49540078c2e007488e92fb128202dc16c8ffb008602c43908e031c0e086401c803120a2398433a84352406022c28980070939034e1a78941016e0b647fd86ad04e6010c0a38e091c0a408c4c084e51d9a0074035892d1042207c1ba82b3223a24d439c91c3123a4bec6918457067215848bf90a30aca19d482880390432085c17c8317064e034c00a852b03a605c2069c01d016e382470280c722c2074c0698f8907a203dc14c81ab1cc115960a3834f13021394766801d125514ae006807d22ba0862272c273028e02dc9e980db214619cc495802100364144730807722c10d3e9d3834f063e13921a7c17326aa3c141a784e5a6f23b321a7c273128202dc16c8ffb0086051c01a80db043219bc4364273816e01447829355016e014402a906f069e4264238898112820b647fd86ad1e0a010c0a38565210614ac18f8ecd003a01ac40f873904460354691840108e2051c021831f1d9a007403584e5104224d419090a305f203f429482728a5702dc02a906f069e42640058147043219bc270c69720a20084495427388e21ab40218147016e02c44a087211c06381c17c831f06423b34851801d00d6208440f8935101a) (q (ReplayFast.packedGroup 6 0x4f45008daf2932335c02884e9191d526650094a1025a017453cc13901923182500c059007a04e463084fd14f2335c50094a11aa6099c6f486a1045609946bb4a01a942354c500803d08de11e423a94991b5e37a46cb8dd719ae015441c8c8f196e0074a52824504d2511c0598d76a94b1a2c9b854a19402014c02d9497991e51e62748dae94f30a8401885df034217340d380af26661352500c13918c2069c01881a109fa17342ef81a5027b458426a82a1015d04e6a4b8c8f293604e4a448d528273010c10e94a5292e323c09e8245049a52446bb868b140201546d784e702712806a5293d5196e1a2c00d81a5034e45846cb84b51a0e06ac0bf80671042447441592fd012237fc1419436827b5294a4b8c8f09fa177c2e6808509b606940d081a7295237a409e916104ce365c25a8a01002e00d4a508d06827b006c0218069103e470c39c8821043a177c2e6808509b606840d1805500a236bc66b94790d5a348c22b8269027e04f453c89ed010e2032a54c01b008601a440f91c30e72208488e94a5292e323c27e85df0b9a021426d81a5034e068c36286a1240608946cb916122aa4f2c02a80511b5e125466b84570b4e04fc09b8984a94b006ca4b8c41032e34bca528de908f2095c33b94a91aa6010c9dc808b00d152a6a4b94a7991e52261659488a94b34bca528d9729362fbc2458dd6a94b006ca4b8c8f08ea48f446291831052354c02194a3849201a2a50c1ab196d2c3658686b50baa176c02d92c708c211942428592a93f015ca4ec35b0475526e237847908ea36bc6f487891b2d526623784791b5e37a494f8dd6a92f02c4042949589fa034209cd1cb1bf502ee4188739044202ec09c8806a92716a42cf845ca923354c1288de8a8770154a1d548f8016031a92ed25d08655236338948b84a21b32a44c1a7034636fe02980c699fb36fc1288d4298a7314c67e84b50a09521e2fb83e70f7152168d09483a17a1082a40c4771b1d4d8e6a682bb1bd931fe63f84eb09d236ca698c05b26c5324e23c867704ae4ee245ac87d1169320e69882571bd931fe2ef85d50b9a176c6418c9309ce31faa3fc377073d4a460d281a1252151f6570808915fd51e66a98cd71b5e35dc6e186ad08de08aa6cdc4ad114d329e34286dc989f313c6b18cf503560c7c6534cfd9b12139c6cd4cf999fa33e42738d08a5571ba49554c53a8f2314aa3dc1a5034e51b48b09470a8f3139c632486390c607eaa3bc6b50db551d68eb843091bb23740335473834a068401a831f031a0482a31c48728c551c600d8021189d098e35a8262a8df4bf4657426384c61b6a7fdc6851ff61c62a36c01f00363122a35c46708d63e646d55425806a5092a34c6af0e61519e1ba891d245951863479460a8cb121c26594638a921122950c045254147e635b91f8a8c3132c036545f808a115aa2ec32b0251516e37491e4a8ab1a3ca2a4169834a068c2c08168a8b31a74367452b8a5601a2a2bc68f090e5156265844ca8a70694a28c1a7002d513e333871ca89b2edc3f98bb8a897218c032544989023e62a23c04102ea0192a22c4b908ee10ca91dc6af2475510e9c68432a8831854a0852a38ac20ce40208175254550fe35a823ea87b15fc1b8543b834e068c063543987fa108247cc60307da23e2075c6c100b603aa1cbc11d02220e5aa1bc321042950d604481b291a714042f380890366234c25f54338d1e1a342aa54318f621bbc2f0542f8c0a01fc03b85e107760702a16c5eb204550ae885802f27f150a60ae8161002d509e30987a9033217ac44454258656502a25fc5e7097d508e3b187690cd95086207862b02c6076aa0fc6690cc21dd2a0ec497091e1acc232541b881e05440eb54198c56054c0ec54178c56054c0ed541588121ca48635413881e057c0eb5411839e41668988638a07340e42359058a81f410c23c904ea81b0fcc3e549358be624d43dd53db8c164f6a9fcc60b27f14f761eb93dc9f933f241288f9ea8171a5410d53ff8c164ffaa04c6290fd1501e0889212a7d30fac9f448fd8bce430c47e54058a26229aa01c4150fd550062ff90dca7ff043c9fc53fd814a442a9fdc5fd0c4a1fe432953f987e61092267c3f32216133c3e653f78a1648aa9fac0a503794fce311859f0c9d4fc63ac830ca7df014c11d53a9a31a47d41b7494fa752253a9f6c40b0c421f6a9f5c6250ca14fa608781baa7cf1a4410b51e181ce47829f2c3e31c121d6442889550f754e2634693890e314f8e3a685208e9f1d3c14c4885910a0b029f0c05704754f7e3488214910b216c4424a778bf229da46ac0e70375224634a86910f9d1706186888b1122153c46a85c10a654f7613882908f771c042f987baa7b70fcc88f53d98be623f29e2c3f3037d4f063ac8fcea7770e540ca53b78c46194a9d8c68d00d94ea64738532a74f08cc90c53a1902223ca9cdc3ff0fb14e561c291c6a70f0f843ac87b6a707142c2fd864ea6f7027c9bd537d870a107a9bdc095002d4de61768330a6df142c0538713227d4d9e2e884daa6cb135c9b0c68f089d4d5e20f9355a1be1ee225dc49b09754d4631287f90ca13f3e1f08fcf0f6d4d3644b8856a6771a4c22653398d7608f2954c3ef25514bee4ab87daa5ab146c07248eb90a223aa954c5ff125949ee102832ea49f145c2c8524d8146442a8f0c7550661) (ReplayFast.packedGroup 6 0xce48be82df05661e24a4481970772173400c8a790e321c6c33587cb25be323c233849108ca15844338b0d193a0104033881f25ce349c0a280d518dd065e3c482450cc2198c34786850d221a34a298a79104608fc49e82df032d29e62ef85cd0142135a49ec245191e124449e880314f216842324a7987720f041e38169073e0e8419a802f023e03442d794890f2a0dda49ec59d08c91e2612285d5078231d43c4848d0a12143449e86dd1046217c7df92c70fda29e43308663047e0b7c401819694f30f042ea8c75048a1e24246893d10463efc36e885f258e1fb42868509090e033c1dc85cd18920b7c11f86690cce514c53c871498930f042ea8c75048a1e24246893d10463efc36e885f258e1fb42868509090e033c0d283b90b9a069c38c871b002e19ac53cc03b25be289e40187ca927b1e2428685090902123463a80cd048a0f2c1dc85d50782173434882a300da1c6c49e94370f960b9440182db258e1fb249ec93d04b2322c6d584f51bd924f66b38d7b09ea31e23c4cc75019a033c122893d0d2202ec151803526ea091410a82f9034e06948b0947b0f1233d46818c9f04a2096423b8ce919de4b1ca1b8d111a1a1cfc97e8813902649fa3c4c245042a069c0d2916103422fbc031878904a2096423b84711a76358c6278d8922360e444b9478997de069c0d29161048a0f2c0d083c10b9a176c6c98c5d1966322ca35846b035636ac3c48d73286e44e42ae8df126c60b6c2968a26927b31d406680cf048a24f441188671f7e320ca298c8f006e3124645913909ea29e2624c1a104ae312490e8ca0991f2fbc647825708ee347a647cbef1046364c89c846b14f124f6122893c98eb091400580bb28ae31d4647893da66e24f2647c82300b62fbc53c846b08e2364a63ac245001602ec066848d0902208c630ca791882320c27a8c8b04ae31d2620c6bb059a4b12586ccd304ae331253ccdab04ae34822b4c5691571203667782591a051b7e36f880c927b18c443cc87904a6093468d48799a6e092468e486799ce095c681485f9ae6095c68e46dd84b21b72411c8231a9a0924696482384a2095c68d480d9ae6094469b4789848a0f041e3837904b209346a686c12236016c8a3943d08c51b7e12c824d1a991b761298d2c8c631ad465342af8d220abc10b45278d0a1c620e3c6852721065e1dc85cd0e361c6434687ca827b1adc39a40bb85464f9a03ac13d1b2e065c69786830176119c03a8dc3038e36bc2938375123a375c2468de904ae48a2293c1c71b5e011409e8d97032e34bc01680bb08ce01d46e1806904a6095c6bb8de9266e375a0e3c0bb00ea071c6e144f384b21b3a0cbc0751b8602ec0cb8de9091a375a0cbc0bb00ea370c0cb8daf038f12046eb4197827a1b1405d84530926065c122949104b235dca398cb7038e37ec27a94a685231a549e141c7827a365c7df86bb059a015c11e8fbd19ae0ce400380d502ea49a20cbc69f027a365c33a80bb08ce065c99280751b860334647419780ea370c63081970196323a0cbc13d1b2e02ec23380751882065c022802100d2208440f84f309de44748e1939f28bd04f603a8dc30176121c6eb40ed8aa6517205dc0751b8604f400580ed1b2e2fbc2938d530176323c02a80511b5e335c2388de91bae4e943448839252a31842278cb71bfe071c00d852301aa05d4697824904331a0418488668177149c6a98bef01da365c09e803d001601d46e180bb19ae01646d784711bd2375c9d2868910724a54630801b038e4cdc14841c790721a241dc83c704ce086499b8330817703b46cb813d001601d46e180bb003e006c6978c610d2e453a05dc0751b86033c09e803d038e0914683817900ca207c9738527025a02c402e8d5301da365c0058c6100e60b8405d82bb1bf61ae422e87350ac2198c93180d5196e4a5c6eb41c78a4e04b409e80b100ba03b46cb81c7124e52420e3c1a31a0e071c53f452797de03b46cb813d00b636bc2388de91bae1a2435a82610dbd03b65f7813d001601d46e1847708d600846f48daf1bae1acc07680591aa6335c2548d2f04924cdc8678d771bfe05f419f81b889631aac49e44a98d661a2c13386dc857320b4411413d8572318409e8de900ea370c0d281a7019a341c647947b17de01cc01f84771b2e375c8b08d2f0cee095ca298037196e05fc0d58065104220ac8a8808d0402129c1848dff05fb1a4ca3142b980ea033c6e141c9921a07fa09ec0751b86452c6d7813d039209846a980751b86452c6d78bef009e01d46e181a5034e51ec2358dd71b2e20e499b91610d120a466978249196e0ee41e38d77065a06040328821103e454439c935300de37fc702874703eb15243ba41c980ea370c9ba8dd6827b4e946cb813988d62fba03ac13918c201d40198a79191e04f46978c41032e007c01f81c9161a03b46a9949b00d20ae43c48de8839329e4a4b40ed834a069c02d801680eb29e46479479027a34bc6cb8683005a13f42e685df09aa29e4647813918c231040cb81a1034e11d401f8b0d00d228044108823050644748a8885f015e4e6421a8201005e12c425483dd196e149c17e80f301ea03b440680751a0e4cac14881c910f207d431888a6961b091409e8d2f0492095c1298d531bd22c346bb4a018d0600b48ed413d8272318427e85df034a06842e681a70062))))) (q (q (q (ReplayFast.packedGroup 6 0x9e41e850e5829e439295ac41701624ad243ec14925a9213685e81cc857b224c43f821f07020af21d7c59b0a2e48fa1a5d3dd10fa213215ec34b075e0af2a2ac057047d514e31690d0a88f1dbc1985119a2321c0aa1bc87f108d50d60838119002d50be8788422a5eb180497a542da17a108aa06d40d0845483e1f5920ea81b42f40e753c9a852076a9e1d13b00a64ad2974c66125d14ee60428d06a75f040c00b539f83b643b40b6539985e21d4a409c8131bd14e461978331006a085a9c3c2ef002d48f63008437247a1552442d1a1080e221294bc19706691d363c992968b0b1eb48c385e10d7a1d342c2879ea6ff09ec16d536fa6220f429b5c031267d4da687883a2a6c70bc41e853598cca19843cf5351a4360cd2999c92310c94cc61e882790cd94caea4191a2a64b42f420e531d87d20c3c9ac530f8066114297ec01502d924364868200a5eb10dc26a52e79a3604f48b252e1861e0f4296fc62d082e1fb2966c11d03854b1e397866ca5430c3c15852978f1a19b26b1c6051ac54a4613c9392a1e70fe48795281903a108293fc61b039d49ee3969392a4d320742115267881e0f4242ec85d1a19498e01893309bbb0fac6ee524b827e186c0e6523d8bae1352056c3e9023a02b40e1522587160e8a90dc3c505611d5e3ab890ea3eb0bb498e51ef87d61092059c04b016505062eb8140a3c311e49dc425d84ba4da24c6c7a9131945f6350948ca2ef0684a1748d387c6234a8a7c5fd26dd452e360937e8457010c115471f801a1c7a811c69b25b131fe33994588d031a0463f44bf8a0212fa7e1c1ef28593e2600e94469d0f0f7c8114e4387d249ea702c257254137fe02193ae9bf7009491e40e181c24b32477c17711dd35de1f18d769a9b18846a64d43880a350a683c3e71a0d24ce0f989329be300b49cc463184c218c22b2c04f0ac905a602c81689bdb17bc9c34de980564bf23ddc3e50f7524b61f7892c9bbb18147c44dd78bfa4d426e1c58322ed36be01b9296855700c41554dab84ca4daa6cbc05927911d2e026926686330c643a54caf8d2632ba6c9c0392665363e305940c9b13016c8fa4d7b807248926bbc5f5286935ce2fa8a7d286935be31385a50ca1359e2fa842121e250d26b1c425038201dc08d4d53903a45aa6a6c40b0fb1351e1f385f71092252c0d891e121a9350e30c8e869a7f189420887e89a77188485d8957039a0d0c3ec4d378fea184c31c4d3381464fa2697c0a5280d34b609990ae9a57183c2f5863898b3316c62c85e0986b30d40e64d2787d606fa690c61b026a073268fc6391a3b462c3ec4d1b8c5a105c3f44d0d893617b42e14d078bee06ca67ec03709564d8267cc6090381339e38987cc99af187c3f487e507ee1c8484c81ce99a7105c9254ccf875e0fe420e833b0579134626184d10bc11cae373872a998b486c0ed4cb7803e19dc495474b81ba1d2a659c0431f8532be01b930e994f00b43418434994304d409b8aac991f1ae43984c8b8d1a4a02643c64d0ff5320e12182e1048131fe184820098f31a3ca324c7584ca0cc2637c1430445318619f8fb698a701440634c4f8d5a013c39c91ee92cb00b434181fe926706840d1891183e207ac4b241478d06051a46ec86125ce051243cc67508651e2623d94548dbf11ec15745278d721cd2157c4cb22a9065e01882ae80e301d40cb852700e21b7c3c4485f8f7a1ff23c4cd47049234aa36fc2450d0a0a8c05d86dd00624bd433387192382142437040718d0a1ad403846dd807202ea293c075032e149c6e982511a8d149e03a86dd0d2209141518527286e065c05d8039006a006436f9489199e1e2464347e392661d723c4c03f1ba6363c6578ddd290205d43f1946e8dbb065c36e8dd28dbf06942ea85db0346015c07c835b25c2163c0b846dd832e095c6954527832e374c12c8d6e832f09142ef85cd0f12065c36e869101760a8c018803909ae149c36f94890f121b7412280bb0062034236ec245032e21e436e88dd10bd1b76122819710f21b7446ec68528ed065e1228197001602ec3c485df034a0ee42ea83c10b9a313c1548c610d0a4dc498092a70fda1b8436d84670916199c35a84d70e2a31e43e5891118ea51b46378c7f007a014467c8c53193a237263cc3c1078e200c06885a900a251fa629ccf90c66314a630cc4f055209140cb800b01761e2449e8822989f09140cb800b0176313c411805b00a63182627cc4f048a065c00580bb0f12177c2e6868526e24c0437086db09161ad426b80c918fe31d603082491a8531be69982491abd313e1228197001602ec3c481a1034e02bc49e882314f31a14293493d80a603420cbc789048a06941e083c7034e065c49e80bb054600c48b08a790a4e1c6433380d12912313c23084650b4216042bf947e989f124467e8c4f18bb11bc5f74c4f9b56094469f45279c86149a49ec1970f1209140d381a3127a1b8436d848b0cce514c53c871905be0aa4586c0c701a124f63c48245104624f46989453104652240688b0d0066124249ec789104652240cb82df127a199ca2987190142034249ec24510463efc3c485d529120f0496387ed07720f1c49e80d110061ff43de8b0d0b5216741d08465066a1244624c03725212c367558c8e927b208c3c49489034a069c49e80170066034249ec1a5034e005c41182450482) (ReplayFast.packedGroup 6 0xea545ca8b15921c0455b558f8142005aac6c2ed08220db2956c2ef25594d061779340a89f1984a27558b83e227daac1c3fd08453ef67de9583073d55c618f957092371d9428c475b80a6246c9f745478eb63c3229ec5470a79562696f8417231a076a998c3e92661561e2f485eb0bca296aa2ed45d20254ebe01793aeab0b21246bb5057a0ae11c483b491b9236560e20887ecab0332bc197557f9e1a0a2c79e491183e62442abec68f08914c3e347930eaacb559454042f588221e3417a557b822600eaabcc3d907ae0f6c50d5577a2620732979c3d91415416630a905903994b863a687ec9faf0c6c9704fa98f5a0bb49794f9d83220c7c0c94f979f3a3ea412b8f969f5309647ce4f9784a23e5a7cecf9d04a609247eb4f9d9f5209347ce4fc59f8a095c1288f9a9f8b3f141248feeaaeb0fa4019803726a1478671a8f731ece3ddc7948f750ce2010c8f05573878a0edc19a5571a2aa0c842ad556fa176468a9c3d38707a155b6474863aaad719a4330876ea4d30f6c934947299f3029467c55698c2a0ff4ab3c63b2262073aab2c3811559558ea4181cea883101ca204a9187f645aca778a90a9d317a42f385e517fd504630a83fd28211d1e1988747288f53a4a2352fd8c1e466249ac01125f90f9638083e512695586302892ca57b547495e924aaabf004c00581288693101c0cd8348aa0b35dc87894ee94cf079ca8249df9c9606ac75a41e194ce07844ef53b19b1e4ec49ed48938c06467c3e54349a176224c2a781cb056a0d22aaec2e910f51d3e3a783d0aab7182c09542ff88060bfaaacc6950ee1555e348821aa9eb0fcca7a5555815204340dd54038c52500aaa9c2e9269b100c9a640ab8c12043405548b99172350aaa8c3db06f637b4aa7d0df238d553631593c8aa971d543e347dd880a1f72447c2e9111d55261ea830c815702ac0de548d87b61ee28e7c6bd239d0bfe42b889705fd21ee13883dd07610bfe174837f29190a3e43d83b105fe0a3a673c3f119cd551e1c393691d0d55161bd9324aa870fc41e855418d221c52447c3df111e5472a9fc5b5036154f6384870f0e995316a62911eaa77110c01d5539a86204f2a62c709298939862008e60aa6f1e5493c55058816541217ac2f506dd03ee1ff80faaa6b1d642f780f31f9d1f7630c87dcaa67049474c5531aa3a206c6f6552f870e5354743552d92321c0a447c0f5111d54ae09280f11d31482609b9208aa531d1c3cd546f882251baa93c6b30cd9538620794e0aa4b42f49255523845243eaa75d4eb10950b5e1e8807d85ae01f2a90c21d057d547e8b28d1b084e04f2904c4050f0a48246a147db8fb6175c8d353f181ea4fc2a8ec3df0be203d40d853c18bee03d49e0551b87f21082925c403249554663308770aa2f21240d8551584ae407a905c03924154d3609f861b069a4d340e654c98d0e1dc2447c88f06191d7e018934a8eb7532479d465b8ebe196c3ad551387ae0a3a63acc7506694b1e39692c6aa231aec398550f8cee0802a86c00b02454e461f693910f9d542e310840b039954261f6876b0c061f3a69dc40b1a75541e1af92deaa0b108485e8782aa071adc9bf8016813709ec04d9244aa030fe420e54ff8d161a1c19954fd8cd6199c3cf512d8b32145c3edc43722590846108833281f703ec3ed54fb8d221c5a3eec7850fb94aee3d892baa9f3145c2cc8601086e1552a7bc6670e2d535e0af815b002d4d8e3d79362a2bf18048af535ba9ae363a03ec07d26b553d630593db298a1ba48b254f38c0e1f3438394c4a9e31d1c371876ea9df0f5c211520f8ed6483aa76c85729d721140c25327a9d24c9c19646d18c42102c85d89570da153a619686950661539e02c816ca4cf0bb493354e5830a039c9fc5391865e1a449c854638226518a2dfc3ff0fe6108a146c271051913ee27d85bf0ae152461769490a9c712cc6f854e18c56058c0ef54df8d7a1e6aa52c407217621fc0e782c10c1a5292a6ec6bf0f35536e2ec85cb0aad52b6a568f2104a23ceaa6cc12d03091f5e35787d6a9af0c8c9fc54d5a1e21082a69c513186b186c61a54cb8be2532aa68c60b27f20c8c3e7491992462462a67c4e71e6953362f883d9299703c40d854c984963c82a63c23705b54e9e0aa93a6a98b346c8b286b70255530e008823aa1c30f9c87054c185da0db2853c729214d52fe0ed8051218152f61f48119015206eaa5dc94912ae350aa5bc3e9296d52e68e586db0faf1ac43f6433b86761f5a056c605015952de1078687065d52d66c382591bf1494635f9250a9671ac43cd54b18a421782a57c253049a3c2aa56c24d04b23caa09dc6b1027552ae18a83d08faf10041a082b50fad52a67ee82531f45529e12a8f0a9ccf014c02b8e66a94b1c843f554a18a4250c2a4dc0571f7d526623386cea4d349a44aa42e785ce0cd2a4bc41321c552460b18370a91b04cc1a652cd8c0a4b323c1c62123451dfe3bf87832913202492a5481801608eaa3fc3f907061082a3dc16103b14f0e3168417278551e617780db065951ce1ed87b6a8df1e543f6546da40e34621d3c3a7083951ae2ef86f4a4370fa490d832ca8cb1cbc8c3546384120cca837c3bf0561187630e906e81ff062c0ed40fba502258a001c0ff000603ea368cd4d0da20732a2ec4b920014d9e2e29366a8b3178c86e53dd8f62)) (q (ReplayFast.packedGroup 6 0x10c9de53978f5e1eb43a3c58d0d7a1e622afc2450f5e0f0c3d683c906da099c2af8d391aea332435093971b0a4eb43a38d65245a51146b486bd0f4615fc6b854458d42010c48a891d0e72470c1ba8d2308ae04dc93a474784ce35d49d686a1008609143d885dd079e174c2e58697239e35a43a38915123a1ce48e183751a46115c09b80008e8f099c6ba93ad048a1ebc3d5940b1afe1d1c1029558a8171a848bf47479af60eec3d583c9284a35c42a48746a75b11dc2388d651ad21af4b0953978abe34e40218cc904ce35d412283bb079249c443a873906ea24549cb93ad08ce11dc2388d711aca35a45668d7b2b8a22fa9d6cc7f1afe5094652801d27594e5e133855f1aea34e41228cc924e21ce448a86a10546589c6bc4fa5803619c4a22480b897210ca2afc267048a202cb0f8d5119aa010c35591f102fa21d41ba962d1b2a008403584672c1e227417c8fa505c6502c10d8df30cc24e5c2af4fa5801600d465a8fa522e558b61338d5102fa0b8c6bd82f9113958a62a4876eac3f202c1e483c306da587c663834317b1587ea7d869d048a010c8f888750e720dd448a962719b205f444e82f92c3e49d46cc561fa9f609146bd82a12716318ab0ecd451a7a350436f8d54ac37010c41f54fb8f621eac95c53c78f621eb464752b9854653ea405c26707920f0c1b6824510161ebc3d692b91aba1af43d1857f1a954ae602192490d7a37d467092cb02fa21d41ba92751b42000423388bf1bc2152c2a4961ea4eb11dc9e3524980861ec43d787ad2c2619b4337924924ea586c3d1857f2571586e6308ce0a5731ebc2e987ad0bb21e6c2c952758f5e1eb493a52498f5e1eb492492759bea1e8c2bf8dd4a4931ebc3d684771b423644439c57f0f45202e13383c907860db4122880b2c2621ccb078ccd88e211dc6c5487384e649244398ccca4931ebc3d6879b19c121ce19f817d10e6241c9658dac90e71ebc3d6887310ea49241ba927500d6158401087a31b4133363d787ad2c35202e139826707920f0c1b682450f5a1a644058d51198e35046ae8471199a207c8e192b908ad33360be84710001202e1338245199a1adc6fa8ce11b7211c4965817d10153336139826707920f0c1b682450f5a1b0cb0e833f19aa1e7466684710cc21a643d785d30f5617642b0859108ae2324466911d123a45fc66f876f0a92148c66586750e49587634c8267048a174c2ec822510e621d49248375119a58742b085912c5a36b4666917302fa32ac93a846708ee58a46c5562d848a115c233847119aa583c8b988bf2c57152c65a56298a9622fab13c6710d9558962388dd4ac4711ac6d154b38f5e1eb4a5956218a9a1dbab0fccbf11de385a566c6971b5d078648881e1159958763d6879cac371e6c6ae56198d721ceab0bc6610f31585635b873aac271ec43d786970cd9584634f86a11a81583e6d6846b1b29497633a86731b3d1416259867b24ba1412b06c6650a41463e8c785e0ac1719d42349228ac130c5414c5607860e204a381c6e705161c0a936d26d0ab9581618f923498df1a84637560384ae0944785434987fa0f54174841d069222baa75c0f129d6532ab00c3fd0c2a466aaffc40d25c157f6010867b08691d7e190875ea1c70fa487193dd0e6921c64168870a9530934a5455fb814a1362afcc26726d5528e00f94a2abef0a846c955f58036019a9b5c2a126d547ae35691eaabe71a94404430986123ac2af8cf0d04923c82101c02d040557be7038734abdb42c40f8942eaadb55b49cd55eb8dce1c12af4c623249d266e4e5899b011225ca68ec6131a39579e3008554aa1b004ca8655e5a22e18daaf1c1330806416285fc5f90b2e42fa950c3e9078a4a82a19c5f70c6a445486a52b1a8661c543d892b0a4130ba4904510785da0e4488355e186f6107aaefc4150fcd5776359845ca7271c1c9c955db8e1a1d9c3e755d9817242624a7cded0eb2253aa1fc053287d090610982150016198412055d7903a0e8aaeac7f5186132de12b8cb68e3f068438f55c183ce5702a31c39528c521f6082887ca4f709f493d461d881218726b7c5f91add1a0601486809f870f7c7e155d3803e0182045c251011521b6027886c92b301444ac53a980b24ea297dc61325f618e2ae8c3ff07f60fe45b955cf87c606caae6c20d2af5572e35e87a2ab93004400580aea683040c9a055c78d261142ae2c5490661570e40d93d8ab830ff469055bf8d8219b2987c4d3261d56f607c858eab7709fc37a5575aaea112aadcc613233556de1ec919aab6b175c2e48ab7956e1572ad9c3ed0f9d55b6ab689609a3b347431d52fba5f62402ad8c3bd218156be1de83b3065d56b68cb83a2ab570bc428c55a9897238caad3c0df0245569630587cea59b124421c866c931b0ffc4c652ad87d64b3228dc51b2559246e178891aa06f11dc81b52678346499a6b3c3e31acd568ea1a8424ab430f640d9502da05a41142359062a05b11c423b902c8b7f0f6c2df471d8d221c72acfc69324bd4d0628f9340aacb55941d1559da2aa11248c886930665566e343868b065d53461f694d0ab3300dc1995597a17a53baacac3d907ae2862525c5eb0bce17945255575807255d26b9c3e31ae5564e1f694230f9d347e3098d1eab230d0457842ef85de0f2417894b0998b1afc9828cc4956f455419942098412) (q (ReplayFast.packedGroup 6 0x1a6c9d6873f11e921ce3508043275a245439c8225067245344398ccb068e36829d6d62710d92046229819d0f6217741e785d30786172c1e486950abe458c8e784d306de3594ac88d3c8d8f0f3422984670f6217741e785d30b9619bc363867122c6473cb0e886d033a0f0c1e4920b117e2044190854906de35c4ac88de0879b11dc1e6819f8d16067a1e6c47508ce06746e08dd5275a157c63d8df31bea19fc39f914d19aa0104a1e911b1aa20d1c35593c7019a32346a883cd07861eb46f782db0576089c5b9886f0e46243aa1ecc7b07860f2489c8376a75b119c8a68d75033a0f0c1e48cd5255e35441b6833f049a067457848738f5e1eb435e8872a55f446ca1e8d88a50f01040be9274a467125c23051b580424bfa8b1c7b10f5e56fa0cec25b0339443645f854b2b893ede3d787ad0d7e1e620cec265033933de01a923298f71ebc3d68c7a99d71ebc3d694de991311a46f44c7b8d7a21de2bf8798904f19d423b8724902319c43398e011b9a1b7c6db47478f621eb4b0c455f8f5e1eac2af46d3a21a225232fc05122c5157e1909558840f01ac0c18d04833b099c0ce86d30abe09143d887af0f5a20443a3866d0cde1a4434a82071bd637cc32f858d0f31197e6a883c30f560f241b78df50d560d048f8873f10ee2f7459b86fb0cbd1d1e133819d1022584c6a882451b5a583c3a382dd8f5e1eb43cc879b0ac20ce416e4811833a099c6a880430da6157c12287ad0d321d1c35e86b710221e7419c822510ea0dd44138c5f00360914034806508ce583c0c088bf2c563752413cdef1b5a032427a8c8c9023160c6ea4747833a099c6a886d307860f241b78c7b1be90b768da91ea833f1ec43d79526833b0b74369855f025a09143d287470d3e01142388827004219d4b05892b122e245448e8183223a1ce48e187250866115c2f685130936185c0ce88e1102e15c48f88cea833b06740cf8810904f11c434f8c8908e224741ba8cf7030600023a3c2dd0da6157c12287471a7a362c021882723e21ce448a8fb708f236348a68d909f6f1a84644d28710db53ec6cc48279b161ebc3d68da109a6163435e918d0cde1e8c23392ae8e8f1b4c2af82450cea11dc4368c890e8e447448b86cf112a58448c48d5c8e8f09142af86d310da322423b8675104e0dd448e88950e8d209e122855f0da621b46448477275a209c7db8d5b1bd2328a7dbc4770cea1ebc3d680431f6e49d419c8181251232ac2c195caa75b19d423b87250a4609142af86d310da322401a80db0e8e010c7db9275067205cc0c18127041633ec3d885dd079e174c2e594e7239e16046f047478f5e1eb46a087471ab9322623b867507860f243bd869d06de1b3c48b8915223a1ce48f88d411ab601646f48d4b19461604626c0db031205b2436c4770cea09143d787ab0d2a21b434e86cf122e245448e911d0e720dd439291f10a461ddc1958ca303020002436c69508ee19d43d885dd0f5e0f3c2e985cb0f5621b433691cf0d321b3c48b891d223a0dd439288270a460cac3bb486d88ee19d43d787ab1a82225448b911d0e4a148c3b748279aba32fc021818124e9134e3d885dd079e174c2e58da1239e362a16ec6d3189a0b74413855f2c3e036c1228d4b09a621b4338867329f63802436c01b08e22254495891d02e60dd4436930700a23222413d61f0aa64eb2269c6d305ba134c4138d0183063402269d6130f5619c43398c691c020a84269944e904f091462682dd1a9611c44138894ac3f4a242388045048a587c00e8cb0ac3f4db403553cda9f637f29d6c6970f5e1eac3b75289830232c241fc67112550b7662684710d2e1b4c12287af0f560b7441f92892c52356a944d6130d6e357434c87ad0ce645fc39f891712624a2445f84871a8a13a463b82d30e6d4a26291854b0eba0c1c651483f8d2e356441f8d5b0ce6139c6a284871cee22fc625854b00364f3465142dd989a584c34b855f0f5e1eac16e86b70b0658a412283bb07924a2463a82e31af54e5e00d801d18894a2623896130d32036c0c4854b117e121c9448dc71b9a13d43398c8500a221b2944c471251224548bf84e71c194a2639c8d2309d20ce4273816d00a2325216ecc4d08e2011422996130d321b1436982450f5a1b0c16e889d1c2e4a248bf489d8d2e20fe3d787ab2c510b7623880450f5a20fc338867329f61cdc70082dd1af6509417c8cb903022272076c03901d931ee1a08bd8989b313463d92b9a9f636c263dcc4d0da631eca7d8dd898f7174c34b85cb0f6217741e791cf07760f24566847d117e152463a8d7b0546355463d8006989b0914369855f2572016462696130ba61a5c2e587b10bba0f3c8e786710d3237849378d4aa57319c412286d32c261a642af8d41008649bc6dc92b9122a1ce411283391b521eb42c1879ca573584c34c9626a4df49bc8f84c7b9972242470046d38abe4e5c6b286d31ad235c402c8c4d8b0211f422f46d38da6099c6ba46d3a72e3594b0986991a72010c1228471257235b4369891d06ea13a463d80c9266a313295cc4710f621eac9d6917d257235e29d6c0430f5a245439c822305661cdc6be84f5019a31ea944c9150e724a229cbcd39272e35a41338d750cea11ac3568021008609149da53978f621ebc9cb8d750d16549a9cbcd390abe4e5c6c286ab048a11dc91684770042) (ReplayFast.packedGroup 6 0x32a449fc045003a060403548378d2a1ebc3d5876f0a46209a279c19d0bba174c2e585d929f620da22bc74b0d3e0e7404884f30d9e00ae0ce93d30d2a1a7c1ce86a901221ebc3d582591b0a3594652802b0ede148c21a88bd238624fc6e18fb7199215840268456927f094469c48c98d7e19b2279c09109e635fa1cec6a9091a02442af839d1be6385c34f925d1192356c49f8915291524fe4648d5b009e1a7c3d687392386115c2b0879d067234121cec93f0abe1aa42468091073a37d46d0869f24ba1b2448b911d19121c9465f8523031a33dc6708d1502f227143d594fb000e1ed44f149c5905e387a464c7af0f5a1afc1ae879a873b24fc2af848d01221ebc2e587ad0bb20e742ae88c90d3e27143cc879b0ac2160c19c835d1bc234f46518cc71bd2013494149c5927e0e742e585d90abe157435f89c51a7a328c2968c18938b24fc2af8091091a0e742e585d90aba232492e869f0f5a378419c879d0ac227148f54de18abe341492e869f01221ce492a4d0584a2348a464c7ad1b2a32d46f4852d117a1ce48e188c90d321afc35b8d511bde013c8f585611a0a1e72464c7af0f5a1e643cd856106ba47ac6a8439d891a02440ce87af0f5a334418f818d110e19bc3308691073a1e641af835d0ac237846ca8deb1aa200848f588c9223a0a8421984b918bd378634f87ad0f5e1e642b0845304e63b7a49fc6a9091a114c048819d0f5e174c2e587ad0bb237546c88de10d3e157c2aa8ddf127e32c466886610f3248043cd493f88a61ebc2ec87ad0ba624fc6a5804f1bd214b445e8739238647ac2b091010f3a376c682c339044e1ca460e4cdf84a22be2492c0910d9120de6ec926312491d2e6ef8695106d1cae01080688d5321cc354882f091a114c24946a98e5612340ce87ab0e961aa46f794fb1bd624a466f855f242a37ca66fcd510ef60f0c1e48d7517e70dbc12695908fa702443d587ad17e61fcc5f846a98e561f4c6ce93cd0cea1aa404886c9122e44747d280cf18cd24a63d887ad2a211f4e3d887ad0e6e43fc39882b30d761f4c48a86a9012221b436447d38fa621b633a867110d91f4e39c86a9196602440ce8d3d29f6498c6aa8c4b0eef230c7d2474b8e5612346fc8e151b4653ec70587ad21fe19d4048819d0eee498c63684b910f222f488e91c3122e1d2c9148ce504a2526c6b04777833a00640138217054231b2395c48d0e5619844948777033a1eb466f855f18722c3c3e994b499bf1aa42468091033a1eb492e8c39161e1b243e98917296a44746688e191b4632246604cd1806a4d7a3bbc9290ef61c8424684530e561b0c35480910ba617644178d910b1e19d43bb86c9122e245488e91c30e96334402b835b256632c46f4855f1bbd336628587fa8eef53ec41789291b2219d435480911bb21b9c81189150eee377c62dc73f10111dde4178091125237648118917223a364433a872b0cc206743d783bb0f560f249e98cb129b600ac3bb84330972316c1509326990f09646bc4929891a37544178df90fa624a2395c6c7091a341434a86910cde1aa404883bb0b961cac6f58d991c021b2448b8915223a470c644874b09ea32e466c8c91006a062406d8051002e01dc6318027086a148c0e091ac8e571a543378d05091a02440ce87ab0f5a1cac49487d3190e37e2494c7ad18711cae37386a90f5a1b2448a91c312521d2c27a88090e7e337c64b805128be1df43958b13056608fc1288d5a9a0b1aa424680911baa364433a86c70d221a546ec8ddf0dce1cfca444ccd921e245a363c7b10f5e19b2246c873091a1a2c0ce94fb23961b6c3588ddb106e37646f087ab0f5a377c36387fd1bcd316612691f0906f06743d787ab27a620da492c4b918b123d63948bf290e702445f74837a9b61dba363c7d30f561eb48b340918122119c363482f8c9a481a1e6c19d0bba172c26b819709a9024643983cd08ce0674b078dad1b26482c8aa88bf08de0a0c17c84a70a4658946e08e770a96317c65a9397000734140d5817f0122000c41b882e90e70f34233819d11ea33346c9920b22aa22fc26680ad10e6045c2388c551956487467d48f588f211c46d2487388e20f3423c8467033a174c1e18da508ee362c6c9920b22aa22fc28580ad019a43040f08cfa8dbf1f8c8aa46c7833a1b821e6c3cd033e119c0ce86c71b2a455445f86dd0fc637ac36f86791be615246ea47e3833a17742e586dd2bee136a36fc6c7033e3754363819f079a365434b84672c261ae46f786df1bd61b9c0ce85d30b961ec42ee83cf239e37d445f85230d32482c17c85491be61cfc365c75d101224ba363c3cd08ce11e436386cb04b209443f191391a791f8e229819d0f6217741e785d30b9600e46c986972416584c8aa88bf0506458c8e782f90d72129c291961d1a7235746ac82912592356c492873f0fc5204602d94488d97114c0ce87b10bba0f3c2e985cb1022364c34b920b2c26455445f828322c6473c17c86990d72129c29188730d96371c6ed8e110a92383439f875d125e1ce4938914d19b91b2eb0986990d964554253819d1b260a0c48b891512421ce4964819d11ea332e36e8dc491eb174c2e587b10bba0f3c34b91cf0dbe001c6ec9271229a3362439d61d1ab21b9ca969626902306746c68d911022367c4398d3d2236016c6c483391f3215842bf8d9d1b42)))) (q (q (ReplayFast.packedGroup 6 0x12346c58dad0cf61a2c26993d50abe32ac6db8de9117a1b6c352c6990d5e1ac46da8db90dce316a269c02b033a0f0c1e48d6909a61ac435a8db917e63502269c68b0d8d12361e7819f060e1bec6ea435d8f561eb43fe430780560c1c1ae8d8b278e36721aec307079e1974015819d0f560d746da848d0abe36dc6d4882f1b761ed4588825112523502246c02b1ad20964246435d860e0f3c32e8091033a134c2af93c71c1a008433887ab0f5a0d746ac86a104a2010c8be8917122a376c88e8739090231ec43c822515f62bf470886f90efd0d7688d833906ba384434e873f0d9224546ed893709021e1c2b08d8889e709440218c6e89a70c1c1e7865d0ce213cc9e384810d8a02440ce83c3079235f412c84d3228e4abc1b68cdd1ab22bb41a1924889e70c1c9e38dda89a71b0435e8d592c363842183c3cf0d4a1aa434d865d0da6447418386fb0cba19c401580911ae2096436689150e7213cc6cf869522c6134c62c8d3c89e7024401088791bbe1a542794307879e1974352869b0da61b9c0ce871d1ae219c43d58259162a1d542ec85cb0aaa0c1a38ec3cf0d521bee24088728da71a6c338809125811a96354869b0da6245c48a87390d4a157c88e865d0ce202440ce86fb1bfe34f46ad839d1bd2312c65182a12c091bee32e911d0abe1a6c33880910e3a1ccc1288043044a0ce437d47339a7a31dc1ce80c918951c763388d9f192e0e740648c688df71a6c3738ceb223a19c437d873f121d1bee6d08c99073a032463546d38cba19c449246a98d361974338802b0122362c35488c3012206741ce8c5505421d7c91a8db7063e37a465546a98d3619c40488d6904b248b448b891d223a0dd41ce8c550192320401f8cfb030649d2352c19d0ba61764360911b00b6427c1ae846108ca12042c9465d80564ae4a7d809117de12046ec43cf879a0f3c22b8dc4879f19746c6802b1b4a067c6e0867501221bec1e78d6d005636940cf8dc10cba363433a80910f621eb435c82590e660a841668c571a8a1b4c1ce43cf805636940cf8dc10d4a37346c68091033a0f3c6a2911b00b60d746e786a91f7e371a354c69d0e7e19d43738ccd20450f3e0158da5033e37043528dcd0cba363433a8091079e198435486fb9b8e408c48b911d073a1df2354c7b10f5a0b7c39943cf833e37043508675012206743d885dd0f5e0f3c2e985cb239e33443368dcf195a1ae439f8de9216e371a352c02b1b4a067c6e08d8d0f6217743d783cf0ba6172c34a9163239e19b434c855f1b9e351433a8d6d049e49ba32ec3cd0cba315c35486a51b891aa63d887ab0e391a966c684b9180d19760158da5033e37046c68091033a00c491a821705f21a546e6865d063e13b4656465d805636940cf8dc1033a00c410b86951b9a19840cb8dc51b1a19d41e680910f561a946de8b150f5e1eb432e88771b9d197663f873f0d3a245432e8add0df2202232ec6fb101113b633a8de91026447432e92c08057067401583cd0d52115c3a584ed18ae00c410b87ad0192321427a90ff1b8d1a9612c8d6c89db00ac1e684ed0d521a946e084571b8a1a7c04886750eed1d2e14184ed00561aa43528dc10cea02446e2874b1b8e1b9c1508c57097244641ce477d8542315a3a5c6a900561a946e0848d0f621eb4a8882511a891a9601583cd08ae1a2c35484ed00560f34048819d0f621ebc6e2874b1b8e1a94373866d0d621ad46e78d450efa4dac62b477d8cf61eb425c839d117a470c40491eb0efa303a3a5c7b10d5e1eb439846a98f621eb43a5946909da1aa425984b500560f3422b8c63019213a464846a980560f3422980910d511e061e684568e97139c01584ed091a0f343a58def0d16115c6fe867b012206749318c67004e0e744628829008a019c2748c95230635641268d7d27aa32f40bf8d0a8eaf01cc047474b89da139c01583cd08ae37f4259845301221b14354c49117c513b60158d8d09da1aa46ca868b0f621ebc39dc6af0cd91aa60158d8d091a067427384e91b3a31f416c82511a79197e39d8d9c8a5b470c39c8d2323d61e043c2880916321be458044ed89ce3672246c19d161d115e3d887ab2a810e76013880a85bb0f340ce8afe809b067425984b51972065c622402b81221aa41ce802b009a0b746c88d7104b235c461f86730d3e1e940ea917e860f1d5c58142dd833a2c3c417802b009a0e7424687ab296a53ec90a8c86840f13b445341d5922e245448e911d23860dd4465404f8f56361c97b8d78809b1aa42468df51baa36541ce87af07861eb41e4804f0cc21e643cd85610b0633541b6804d125237ba026cd7502fa008402680910d4a0752027c6a9091a37d41ce8dd51b2a00ac3d887af060e23246ba80911aa2013c010824d05ba1adc6f784f5191a115c40f820688af1ce48e189071a4647ac66a83390ac2062432f43079aea36543aa819d0f621ebc1dd85cb07921764198855d196a0c1c2968ae90cda1afc436402b873a1aa4246802b1aea37cc6fa84570e9621b61268d508e971a543d787b11191115e015848d1be61a54a7d8deb033a36542ee85cb24c6317c26e84b915fd00ae436839d0d5202443d28457122e245448e911d23860dd43a5802b1afe310c6cf825911971a7c0108725250e517c21985130c2e20de24d85ed119500ae1ce8091033a4f4c01588371aca) (q (ReplayFast.packedGroup 6 0x140431d480b83de202a409c8092341202e31b91171f85202689886368fe30214ae747e3a342126c05c850121311f4e1fd841c8f4b5474475853285af0bdc16b479b84e202e44424787814a4ab23c0d0e30fd91dfe30f819b0a262174ae0477d87e6070a3afc417282d1d2e30493f486630fb419847479e6a11c479d473b87c243bc6f6473387b651fa38ec6110a0223f237dc335031a0cba37cc1f323311b7e1248f308dbb52bcaf846d39206252c6f646cda31618d2363c8511a191aa61fe8d728d4b213c38b46958c46164232fc413282d197631485e08cb7104c860457f89ce3e422afc6490bc1127624e90e08a5b570c6bb44f3a07e193482a44ed87fe1082269c4b71e9d127640d948683ab11dc33a81d4891b11e433a80210866475c1ce446da40611cc461435586aa349222bc6610cce1c621e7c0f301de280a1e6cae913fe03c44c3439d807e11e40344307808a007c8ed42dd8c4e1942157c76b220d06760f181ed12f502b633d839c81233dcc7b3846d1eb1013e2ab933b0ab101362fc864e805700b421a4003805601340018dbc80570244285819d009e4f4c0018cb10056482c19082dd1ae10246027819d0056482c15793d3000632c41908d710eaa01346c98091015a0b768aa848908f637546d484572512007412c883f1bb102b605687ab0f5a10dc5248bed17ee2fd430987f128650abe0ce802b2416013c19093d30f5e0eec3d583c9288d013e0ce802b0006013c34b8cd10b9617642ac82ae809f00ac02782af917e14249e5404f800635c4015804f0912000c6ea8003033a00ac90583bb07920cc408b82591a022642027c19d0056000c0489155055e0b746ea804f04b22be2027cd7f0f561eb466c804e85bb067401580032c2602446b88af70d6a09346a54003833a00ac90583bb0792000c16e848722190b76026830705ba3732183c89d00550b76001802b033a482c1dd83c90eaa0cc42a582dc80070134015819d0d2e02443d887af060e479400183cd1b8e0f3c8118cca879f0f34026819d0056482c1908dcd0006584c18386bf1b9e19cc39f82f9122e24c43ae852305b90f36001802b2c260c1c3d887af0d2e47940ce920b06421a6417c80390122515c243882f117e148c1e68dfd1c2a383433887b50d9247f432d43cd8056121c8aa84a70072515c0019613060e1afc0ce86991b260a0c04883cd000e19c41e743cd81220674015920b064200e4a2b8487105e455425380031b260a0c3d692d30799000e0159613060e1ad40014307833a00ac9058321060e1234001849d090e1b7404884d319be3552269c19d0056482c1908307091a000c24e882f090e024426987ab1ac24bdc6ad44d3891a000c0ce802b090e024466f449d833a00ac36e804d2c261a6490582f901221eac3d68dcd1a8a1b7c3f18dc51b9e19cc39f847d2796369429182510eba14b4497448d8056122c99b86de80070674015920b1b2657dc34b8cd1009a0be41418dc1196a317c243802322aa22fc253852300050c1e015804d2c261ac41838dc1090e20bc3e98df8860f0c1c015848710e50f3670c8e0b0ce61232183c19d005601343d587ad1a8a1b7c3f193cb0b4609443fd8b0b16262c443f88dd0833f1e1458b404d809a00ac27e87e30ba6172c327819e85bb1f8c9e5404d8056013427e87e32796168c0cfc63f1861013627e86df005702440ce830709fa00ac0cf804d05ba34c4360911b00b6458c19c86951f7e0b2c89c8465092e15842bf849d079a134c6ce43cda36a22f488e8937122e0f3470684eb192d0f361e684eb1c221a7494c43cda046325216ec04d0056067c183809105ba36546a880210cf612cc0218433117a23144148069049a35d42af8df3278e37bc24e86a70799127664684eb1bdd0f366ca867b09fa01541e68def0dce202439f8df50d7a31ec91943cd85a61d1a16ec04d060e02440ce87b10f5a19c41e68d3d04a245f4279891505661ce416e84b718a2498c064866118fa37fc32f42dd860e13f416e43cd860e01340158091236a447448b917d25b21a746ae8c7b1a950136015819f01221ec43d786cd1b3237ac010804d1bfa1ae433686951c020f346aa86a104a2010c29543cd8d9a00ac0268dfd033a1972026c6cd1b320c1c015819f1bd612746aa91630d2a38046ec805b033a446c3608d31079a12d4631803101220a84109846505f216042bf9349063e013224ec6cd060e0f346cc84b518c600ac0cf8deb004202441289377019232421e6c30709fa0f34363802b033e0c1c27e83cd0d520084015819f060e13f424e84972372447448b867500560c1c27e83cd0122115c63d80070d3a1b2224ec02b033e0c1c27e83cd0122067457a84571bd6094489c8d5480570c1c27e83cd0056127422b8db0893b00ac6c5849d1b5a0c1c27e8491079a02440ce87b10f5a12cc8da8af5223a094448b8d412a22408c6da449d8056362c010830701221a2c3668db10cf612cc21988c11246127414184ec893b00ac6c583070d9a36c42598021012219ec21988bd0e721a2c0ce87b10f5e127433686b10d6a1a946dc8d411b6e31641908d6889db1ec43d792c90e7636d2026c4ed00991b3618384fd0f011b1e22b8d988d53115c6f5465d80b63efa269c4eb18f91236811891925910f3e9648921122e4b62183c307079e19740158091033a) (ReplayFast.packedGroup 6 0x315a048c8bf22aa130424f84c3098a177c2eb803924161a5c00190db06421d94869866d012203ac35c94ad23c10246048893d2472262a62fc8bf22aa128426084c50bbe482c01c86cb127a316e420851b22c2315e02a80d0927b000c7ad825904a23cd4792893d04b91b2e45f854922aa127c26185d70a46482c17c8697124e4a2c7ae8f611ec64e6433c873f0cda1a643578f5f0dce1b2a62ac1890b0211f42a585b0977f096c0754bbd8a96062498b4b898a9645b24a7c5ef129d252600f804100d50f261e4894895df0deca8d4a6797662cac3808ba292430e0c53348f58d0a1c5a44fcdfb23ae4cd23d8c04329451e8e165949c8793255c30e43698f5e1eac349962880df0d7403742398d3e4c7a118cb890e5230a20b2c8f516ed01be1188df90dfa0f241188df902ca36ec03785d30bb208e435894b30f620d7c2c883692702588a11cc3c9046237e40b28dbb00de174c2ec87a30b1e11bc11c47a38f460da458347b18f5e1eb435887988f4705946dd845507932bdc1b4c2311bf209ac037423182ca36ec23880031a6a08c433b922908e201140018d35003e4ef2118c00304ae34d20b2cc550f621ebc1b481651bf21acc118416597de1e8c1b480031a6a19dc44f8cc10792454448b88651246059470f93c71c2a2bbc266892118d92bbe34e87b10f56589c9788e0a9243000c69a8677094e132c3818e0a913f000c69a867706d2379c6d7854b0d1e464470584a7113e31b414591b110ca248c96493c71c29227e1b48de70a9646445f784cd0f4711e46e843c9800634d401487af0f56080434082f9244238621b4cbef1b460da423b8df886d3368c6f3806f08ea08e699b8dd084631a24336416598f6379a037cd8700de05946fc823918ae000c1188d348473387c0b28df900de361c0018d3506d236ec1e482391bcd0f266c380031a6a094c6b0826d2b210da633b8253003e11c465b9229177e0dfc9944239847205946fc806f1b0e1b048b188a30d2633946d1834308ee2efa11cc1651bf201bc6c380031a6a094c1dd83c91c320cbc1828b9f17362bac238834304da36ec6f38c5b19c905966f3806f02ca52cc70f41659b0e317c03780030f621ebc1dd83c912420cbc5cf8b9b06820d0c6b08ce50d6a228c3368dbb0d12588a037c06f1bf2059411c8dbb22c6000c69a8d87003e094c19c8369037238643498da306e311dc5f7436982ca08e46dd86c11b0e05f467288a31bcd01be0b282391b761b0403783c30792379c1b488a306e108e60b287b10f5e08e46fc86b50cda09843d14239800634d46c38231996e060c68c41658672361c0018d3504a6007c1e187ad079235841b7836d231a36ec691886f22a24d4c70c8de7113e160c10089b50cee37e2037cd87000634d4129801f07861eb41e4806f067208c411c8d6106da059402c8dbb1a4621bc8a893531c32379c4da889f2a1e37e211cc06f0f621ebc116805b047236ec33687a31bf22b9e2388bee8f47361c0018d3504a60eec1e486870d12566c70c9623060a2b9a118c3c307920dbc02b837080df361c0018d3504a61ec43d785d30bb201bc02d80571b7633943d18e1f0b2a0d0c2b58aef177a08c4b1184710cda1a246fc47a38f5e1eb4a6e406f80de387c3d18c5799d636ea3d1c06f1c3e35846c380031a6a094c3d887ad0d5a1e8c43a856525ca0acc672805119360aecb0a8e148f473584356806f1c3e361c0018d3504a6007c3d787ad22a6379c62b8e1926a6218439c856525ca3394028858319361e8c15d86b71c29315e3d587ad29e24a54a5985231b46209c6fc406f9ac200f46c380031a6a094c00f87b10f5a01bc437915126a63864634805100b2326c6dd8c6309ea315c70a946904d931a66c380031a6a094c00f8d61007a01bc43a837519ca319e0be806498c7588c94a8de69243000c3d783bb0f560f244904c5f800634d43d787ab05f20c14a648e1892431a1c49094c8913f000c69a87ab05f20c141818e19113e330262dc6c11145315e1e183c90ef60dbc8df4c55848a000c69a82570dc237e206fc0df21da0ecc2124579834617fc8e4857903b53146a1781b2910b0e1c4424c4b8a2e165c2aa41af81e206ba622c3c5076e0cb2621c0972b1d30fe04e91ae92f73a3476881751d310f3e4c8838715d50f361e783cc92cf25ec0f18966986b0084a3a806897eb003c92b4bf38fea303a5f6c19506a206425f1d01321023b144848fe68fb3187485c91a08fab0f549be43ad818a506a103c6190f52144c2f286351202255c47687d90faa15b41d68206913b17a444e4b19900623e2585d2ef12052c061ea838708412bfe1ed891295fb18ac32d4afb8c4a1f92276c3d909d92bd62738f6e95db172c2e9865295d310443f54add9f223d942738f7094933cbc7c782bb1ce527fe12482571ff11b7e36f8f1e81c303841e8457f8afe3d924e2c045140126362738f8e8e2b029c26b46a58d4a1c524c3c2491401250e2f7851301e6253a49bc40f03b524c64a190e892531fd44c64925a64a5702490d6210659196e062865a923312d42598e3891fb0ff4a7748eb86f24e3a465cf492b523daa464c475281d230e06292b6913b0f6c8cc480b8bd6202a442d5c1217a50e243bc3d929d521ce2db8c3490db115427b485d83d62024ae048518fee51ca41fc1eb2c0120be8cb84209037))) (q (ReplayFast.packedGroup 6 0xa440058033289238f433888610e72088c0668a488ce33de4752868123623e4c63c800685231e24003829105160c0e0678e3c85734ecc23142918f12001c0598f8104963a94014821d1ef2344468a918110c2219439c892304460acc1488f8f149219c418184a70cc21132148c6b90e6a1174331857b1bd502467bc80b31f023a946888d1500721a5c1329263042e38f414180230522119c45f91550a8a129c12884711ec602449d98c691ce621040398edb1f120ae4047429181663e0412880390d2e09949318e3d05223e4c0598f811d4a19cc02180232769249e350869b1e5e3e3c02d825f1f7d1c0e12c936d127d19662748e7288f744e4797430388f6491a11cc549117d07ee2388238838f44e47b140b39d4a071c7bc81fb1ede39cc05983030d124dc2059c01d007e091413582611e863cbc706806501663b6c94f830389d23d8a0fdc48b1ce64e9499b8e3d1e86008c7068659048a099c1308f1d060607ea32cc6890e0507ee7978e73007e4e9471e80651042207c8a8873903f608048d882830cb2001c111946114911c0e4c089271f1e13d47b1421989ea3e3a0e3c1c700a63cbc10c8702838f071c381cf1d1ef2122c13386e0838f3a940e391831e5d071e1248e111ec611fc4a280d326e615847c78f6f0d4e032471e8703000e071c1358f4322e6382c76d4e119c2203347b74e11849211bc06487b109ce38f44108f8f22a20b4c95591b1000d0866124801f0d12002c0288edb1ef2122c41c9295089e3a947c9852302ea035410c4e0d83023de441c8ea499271a047c940eb81d6032471e40eb8162343c689804308f2324c0754e0b8b023de2700caf51ec537f663e8ea49bf3002c22f4df5a7f2356c2a68dd69be70fccad24def8d0e1a143e34c7783b2075c2e28c769bd7113422784c9098214ec2f04de986424d2a6f3c00f001605b20a2c0d5068605dc0a24703896e19f48d893330e0537867e1911703dd377e504896783c62a020cec96703ce06744f64ddb87b246626ecc4150fd137363148dcc98c309649e7404b8096318215ec40105790a6e001829a83df07bc6954cdf8b36337a442c3d511092efe0018bbe835f17c40d74dd58346525a6e8c259250d19c633892c89b9f0dfc9044dcd82b254da6e3c69b2c4d05062e7814098b7165c62d4dc583da5332625c5f918950abe1f682ae99ef061c67b47658c0e576a101c6830405131e26387648e171c2c948428f87ba0a3a19dc2bb0675333ea5f939e8117010c04546bf8d7e540a1d2c3a5199d31861278c609b8755f4aba43c787d6568a177c3c705dd37060f595689b7b07aca084dbb83da551a1f3c3e727e136e6001931c828f094c0a341418bb6050212ec00304b936de31695889b6b000c7eb4db187e253126d6c629230e09f46564da98c5232b43f44da58bd22c5265ad29b196a4ada6d1c35b05b520be417863899231fe46484da18f56550a6cfc7291f21367628685a923fd36663418c809b2b0ff4aa2924a9b230dec174954899d318448cd4c7399d231cc15d8d089b1b0f64af64d8b87fe1fd4adc4d878c4a1faa6c2c521240935fe20683769afb0f642fa81b09af322c42da95169aeb144c1564229871e08a26b8c0e72a2d35b631381da9ad3078c2764d6587d20ac26b0c59d0ca934d669a83ab2a6921462f488509abb0f64a6a94cc9ab71fe46c74d598bd249a23bec60b0ef91de628687789aab11cc9a7416f82de05fc7594d5182f205fc7484d4b8c3a42cc8e34d458bf644fa6a0d6031e56092478b4d3d85d20dec9e04d398f0a4d3269acded21be2c02692c61b026a328a682c19b0c3e341268fcf790ad63b52682c49b273934061ef81ed2a5d33ee401911e99d70decaa94ce58e9a45ea670c7911949223e1bd888e99bf1dac9a14229845245ba4eec62f13ba272a66eccdd1dd606047474cdd82ea05f47584cd988062f7a070cfbb01c13356a4181cc997300440058cb8999b189c62b4ccb87f6541213ec27d272533261fe8aaa97b70ffc1fd8bdb11862db2663c13520b1330620980c503ad32fe09681ca997b42f48d04cb98c4e439406081d8996f31b43f44cb5817a21aa658c60f18c532b63c8878b0cd932ae1ed9355084532a63fa8b0099131fd46444ca58c521f92651c1e707fa326ea7681cc99331fe464bc3ed0f95325685d91a0992318942fe87e918da1faa646d5d9234132261ff8d1e8f4b17fc9f542ad8be203d43d2422588ea227a0e4c01f0492010c0e4822485370a6c15683d0990f189439b4c858d3e19d423486c89903008423a8043288531f603b802f10d531ee8608c7787660702637c5fd0c4e0fcc2128289285646740ed807710d531b635b9195223d31ae0ba894880571a0c4a491d7005531a602a845e98cf00fc9c54c638bca18e2442c1e71109317e289860f0add316e311912a98af17ec28586529317052c0aa8c42927b1854abb86368d771aec166835504791e663cf8fa90f312296019930f08a2225634987ce8ecb1bac8f946cb88ea538a262c04118cd042e35080430cee094c00f810b044a050c035837f265222520a1c6771149042e350867704a6050a075c04301161ec2048c09118be455426086cb01d63d5c7ad847915ed03ae45f9155094213042628c5b2415024604889271eb102468aa84a1117e482c048810b22c23d648aa84c1098a) (q (ReplayFast.packedGroup 6 0x12c7a98021123a0dd40fa8f63260e39cc92386c109063cba0fac04b1ea6022c7c0960b1ef2245c88e88270a4607d2134c04b1ea6022c7c0867524521b3c7b1808b1f021a8423d419781163e04122819683eb1a7c0228915123a470c1ba945f24ea15840b985b0838f1ef4645419784ae065c78e410b808601047978fb91db5024604580911f0103b633587188117012c7a980ed1e86022c23a810b1ef106e646288290f61022e0768f4301163cbc021804b1ea600847bc81c71e3a092499b8f6f113e38f40fa81b88473032473941f59ef203b47a1808b1e5e071c78e93371ede09ac124804b1ea61abc98091cb000e1b8433186cb090a22f46278f62838f03b47a18f790d1609a49b88f6301da3d0c134868b266e3dbc8e5898c82174cdc7b740ed81163cbc021804b1ea600846878d13049a03b478e81c7021621bc43a911d06ea23340358f7902e606040be8ea51db6036c94f84e51ec63e4c8f5867f0c2e10cc392849b0bda149449841c781da3c740258f5308ce11ac2548f628217022c797824d0086012c7a98021271a042c7b181c71db64a7c7bc41c781da3c740458f2f049a010c0258f53067e4b9411086a705663e3c9558007015a57e471e410b81163cbc126804300963d4c01091d301163cbc1268d230672159415989071db603b478e91eb0ac2042c00392ab1f1e292439484e125be099c589410b8c2e012c7a980211a1e344c33d95fd0866144c41b40ed81163cbc126804300963d4c0108d0f1a261a0c076810b1042207c88e91510e72470c6f88ca712ca08049a985ed05060bec18081c71ede07d49b98f630aca348c8f58271067a08762898617093622a20facf930d0e0a0c0258f531be2129c39c808b03ea01b40038219815a0c0a0facf2f1f1e29249c241c780963d4c6f884a701163cbc0218021113e1b2c71e8007107606e60648f8f26ee39ca085c08b1e5e010c0258f5301da093439540ed81163cbc126804b1ea60084233846b1ec63de4359929f1db6433c0be833f03723e4a045c26101164dd47bc408b9ede022ca1f8d3101d9022e0458f6f059a13ac7c740ed8cb23d8a045d1831ce5012e045804b1f0220e47bc404b80963cbc10c8f6301da3dbc2748e7300a60872076c1c7090e3de2025c1c703ea10e4025808b021603b478e410b82160dd448e82510d42071c233931e83eb042c1ba891d04a2071c233808b195e502c7c9410b838e119c08587b11e39042e02580b3011503b61328cd0809709440e3846701163d0c0858f1d01da08e471e82a1284a3e4c339804b1db631f40678e731ede13a40fa8f6281db1a840e384670116207c1ba8739123a4b2c8bf8edb1f26036c6579425109e03b211cc04308ce4cd210ec2191ec608747c78fbf04b6381478e421d84323d8c7bc81c7090e2bd210cc1c703eb11f47bc41c7811600dc9d18f930ce607d40e3821904723c7400f935322a2245c10e9361000e371c7c7829124523d8c02d8f98852311c423c8f791ec620447b7421d843a022a11cc08b117e08762a58f788433022c0e38f2f1ef2152c45f8f1d0216022c7bc854b117e3c7479781c703ea4e8c7c98471003e3d8c9a98c5510c23b6c39c92ca838f022c7a181c71e3a02ce13280b2838f3d0c0e3821904be3cba10cc2191e85071e10c8f2f043a11c40e3421d83ea2be210cc08b043206347bc42199ef2086404580371a2234542a59191089e198410e847108f23d8c7b791ed08c5087602186a1003e07d404593a30a563e4a10cc08b006e004c7bc854b17124644091831d19f107d6045824504b23d0c059814384ae3c72059c69719a1022e0a18f63011608640fa408b82863d8c0458f4301663e0475284670e0508667bc80b31f0219dc3398f1d04723e4a0fac08b1e8602cc7c08c611d49050e0458f431ef202cc7c08ea51a2211f40a18f1d177e22fc79785491f2623bc4208eda8287050c0458f4301663e047528677234a0954997414381163d0c7bc80b31f023a94688869f0d421a6c7b18f2f1f1e11f45df8d971b120b3478e8edb0ac244a48d2804102ea035419c88dc811702cc7c0808b01231a7c4938f628117344468a808b1e5e097c0488f1d00721a5c6d58bbf04ba085c7b18053052639cc075c6bb043102467bc808b1e5e097c0598f8104ae03ac71e81431f7e3e3c04881f508fa121c700409181663e047bc82571d4a024423c883d1ede4544266868105fa3e4a0fac08b1e5e097c7bc81431f7e3e3c0598f8104ae03ac71e8eab000e1b9c33b8ea500524c7c48b9151121e1a04100873d1f260be434981f4828702cc7c082571d4a3de4029805b00ae39cc7b18edb08e213a46358f6f1042121c8a89295192503ae0458f2f04be3a940a180eb18d64c1c76d8e731cce1e8a0a1c0b31f023a940488479107a3dbc8a886708123119c12f84711ec63ee488d8d8925463b6a045c08b006638f40488f1d01663e04125821d00864cd4075c0b302863e02045c0911e3a02cc7c0824b043a010c7bc8d0f1a2603ac71e82911f261a4c2a4844f08fa121c7b18f6f09ce13a40459334852302cc7c0824b0cee0a4475240eb81223c740598f810496087433b8ea501d63e4c148d1590d0103ae0598f811ef21a4c2a48451089e133423e8f6f1ec603ac32c421d81223c7423380b31f02092c10e8f79008611c423c8f631ede) (ReplayFast.packedGroup 6 0x17a470b4e198a021ca44944e17a7b2445440d4e158c02310c22192729c171af47054e119bfa19b2706c603233e1f1a705c4652312380602a8cd2911f552c44745198c061f2c3e383b50e1a1c1c3a68ce50a324b1a3c6c4110f1a1fb26fec51d273137a60f191a09ba31eb43f5834b076604ac2f08dc78dd6447a687d2df0a2e18b46698d0f0b2536de1f780a303851f6e28487da9b53535c0eb41df8c5650a40ef4d91a1d6364265ac6b1196a1b6a293ccad1b52329420a85269b5730fc8854d978fbe31b265ac6870d0a37ca5dfc417196921f60df9407076a0ecc04e809310f918263a580a50c1202ac0808bbe9b2b043c9a093e9187e361e0ab81909abb18ac28b8605034207648608c7b28520f0c96e4d1584e2120a689c3ef23b1329e3158c6b03b2329c63d4d11898e4eca272c153282e50641de83b31a221394212809d0b8e03946354d11821a04046354cd18a2e1814668876b2a1204749568eab0ab9343e2ca859901a5334630585170ed604742cc8558994f024ca144c93882e1e54a484c85aa9e4f6263ec51f02ba041c9424c778296055461f487d90fa31ac87281d68f7731ac63b452f8a5e47443dd4bbf83820ecc63581d718f6053c5df90e498d703047e04c61a1ca4a7262ac3a5081e18140eb90c102b6174461f833d18650e960609412869b0e941a6493f927e4ada627c5e90fee18e2619c11b24252efe2e8833c927f030449f48a587e6182c452877d006e32bc228868f1be52e263fa842095f34a7488593f918fa4ada57ac50b23fd292636482fd0f8d27fe344898d8fae1b624b2d2b701a636da4a4d3fb0ff2133a49fc0bd02361d2a0a1c623028524ee89780170886155a29ec53d0f8d24de3b590f492630ecc144492788ba117c330800b089924562268c4a921f164435e9246920f1dec2b6489f8fa20ce444f48ef87b20e1c53e8e8691c30f041dc8c9091bb105464848cd8b3a016c32a88c98bfa1ff245ec383115307b46ae489f8f3a1e14020483d91ca14c241dc6270bfe194a41cc3f3192120de42a88491b8920561ed9438902317fc32745078bf6141a3e2c81d0b7d1e8e2088c908f1313f432a45358a6a16dc29c4777868e07223bacc330e7b1fdc3fa8c3c8e5754243b592968e4b407c1268ff88e071c0c827846b20d91c0e23b847120690cc617683308b7737b44a789530b7623a463146cf87b643cca3946cb87060dec4db45658bfa1f3a19ecc3f25c6020a17dc2fb06790d160808c3e843b189ca6b81da80571ab4341802100562524410881f223a454439c91c31be225941008d230aca517c2f683dd04e20ba41a2821c8d93132cabe46c187ae107a2b8c02d0ae11aee0a8941b031e02f4060912e81bf068406f85e08d3f0fec8cd469b84f6020a340c3ef038119ee1de90f88ce749349fe845727b519c634686eb0cd919660f495e28ae3329c34188148a570ed43e287528a4b00e46f444e5837606f41d985c503b5134e394879a899b107485e91a289530f546c544838812431a240c5ff27e511ee2fc85b088db3f2412b82491fe9118e1f6877488670fac67c43aba34642f4855439d87aa36521a5c3c10baa1faa19ec9191c5d0c761c28d72861f02241a58d768607394c80c84b720490c06a0788c908ee41fa17dc8cb1232134a155d4a91fba09247d74291848e3fe2140d01f1fba092c7d7426993fe3e8c1288fcc847b17a48618dec8473455c0ff421987d23ea2109d1dd0bc107d620a8d8683ab0eac20f41978bd21fdc65541438a2e165c2c9410b806a156a075d12f2269024688d95bc8117181c3e7406ba6723ec43f2405b8b3a490a029cff10f7a3fca025c36706c20f42020c08b1f02012c7a9847701163e04029936d0116012c0cb805b092e12447b78f530042014c7c0839d1ce6015403580431e5e1b04020406b8116012c02d80911e863d4c7c08dd11db600840298f6f073a39cc0359335030237f471e40918116065c025805b09223d4c010805302164ef4045804b01223d4c029922d1f01016e0258f5300a6022c7c0867500b63d8c34f910f00b63d8c022805300963d4c01080eb00d605cc0458f810d3e065c24986751a1e344c41388790bda1b3c48a81d50936470c7a1945f0ac2144c30b88e1102e15c40969445026a04dc797825f26121904540893715e103ae0458f8100b63d8c34f804b1ea6014ca33405b832e12047bc4041808211942c08eda80a7014c003805b1e5e09140458f811a22345412c82571e8608e478e405b811609447c0405381163e0402982511e5d014e0458f810286016c122804b1ea6022c7c086751a22014c7df8f8f0d36097401887771c79016e0458f8104b23d0a029c24501163e046888d150022002c029805b1ce63d8c12c8f431b5607d414980ea83eb36ac1098217061e19843319145047a0a041aa419780963d4c0458f810cea344468a81f5048a096412882571e863cbc78e8091032e3dbc11c80070d92245c88e821884731a4415180bb042a0034005831b061e24ec8a2866705020d5411d419784723d8c0458f8104b23d0c048804b1ea6008433a846d190a38f448b8197223a4bfc003423981163e0412c8f430122095c78e82511e5e09140258f530cea344468a914b055611b471e41f584d2012c7a9802101163e0448e837503ea38f41488f6f073a08e2148c30303eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184440d890111ae0bdc485881d1206212457c88db0622092c365845907b23a1ca8d8b6088b328844ea8a1e8497179c308881b1202235c17b890311a22124317824b145a37145c2431181962be430885e71036242c40e890111ae0bdc47988da8497145c0d186030cba36c414193c30936105c3d5862b2a121dac22c86f70dd61c3c3e08599097632b413b850f08524b7c6fe8da10aba1c8495583112c1213dc030824b08d62712479d06d2156290a46dc9af11ab41b44ba4109834618bc084480f901e23ca302ce5109724022263c09f012a437a17bc62b28de538439084c682c30fb43b487c882bb50843158c7d05ee057430280c1017a358c61983b3013a4f220aecc7d284218ac46d80b1218207641d983bf02ba058461f8f81037650a401a88d51f6e18744ad894b27b2523437b82b1132e0dec4ca48d587b632148e388cb11a9236e49988db1f6d24ce64288db11ab270c4dd89d713421d6417483ef014623547e742f7938226e44f5837b07aa352a14cc3d7238d032e0f581f3130a07cc0f58ca71aba18bca1080df18fa0bdc365839b0ffe4064065829913cd032e31585170c0a45dc06080cb18650a663b99029053226da17bc1f3194e037ca1081eb1aba24cc3178c7d0d96279c08489cd133a32144d74109a53a0574315841718fa50841f7880505ed037e3178af90212037a6aec7f50fee27a44c28af913cd329e0f98946990b0f6c64246058c0a18ac6ae809d18f531f63158c7d194e02740498c6b285207622e0c7a70eb20dfc17480f30b81329e3158c7d02321eeca148c6b1f011b36366861c898f02c4883411987d604640dd40df8c561eac9ed860b221650ac26380df194d042631581a10ffe481c30583f322164fe4a158ca7020e042406f851f098e40d2898d4ef16b544663088a049f0343041df8f8118f53d8e25195ba9d2309147484031843600d4018877c9a1f3cdca678f3e8eef058c3ca8d0e83bf4fbca7094c303bd1aae35587769ddf3d8c77742f78fd20bdc3f5511588761242887cb8f221b1ca461c51078c2245727f2c737027a5022184c30506113f762ed83d08f831f0438492048cbb1eb432e4fd78c5251ba7eac495091e1a248e546e38cca1b8a0efd4e12902077a7d3c6bd2a513e8e13b80829f3747ec9d187ce8deb17a42f58a6e8a8f180c79287cf0dea467a148d3050b210a0636b8450849f093c129824d1f35093e7d382491fa9091e2a38247049e529a123cf17048e3caa12ac2810522093c12a8fa28e4b1c947eb82511fb9092e030824b04aa091c7f2424ba022092c7e9429185223f32880d35d0b1d43fe79c824d1e5143e6330930ca1e717a42f389ce8133005c04c808296ff17a42f38b7e99af126c05c8cd6a1df1fdc61b50ed908a536281cc0b92071337e3018cde88b3145c40288030ed6542430186290e121c3c2aa8559195a231c2c78dfd08b1370e22486931b85431e3ef90c6a1d70ffc1fc8aaea1bf50a494e50db8c0e564a863c70b1959430e9638dac9b8f371c09550b98bca296285bcf6f15a942d62c9858f02ae3e6284fc6132ad9243e0a9862b121e49027f6cfed211311ac23b8f5a9fdb3d1c2388f4c9d93421c80c8fed211224247645099806e064283fc037025141b61ec869ea09f1a2422842f78f161eb482782f727ba32b2827c6610cca198c17b91b6a0731854ab35035a77e37ca03fc6ef00fe1292249c26d2796124a815c6630fd2409609e87ea8d971b2c4df83871735408e5b78b930e6626ba80fcbdd0706279a7fcc2d91fe13fce2e393469fe30bb41bb4fe787fe32a27ebc2590e4933f626b8cfd09b53f2618b8da09f83000ca554fb9a07211dc238902a9f6f3e944e1837b13753ec61ed8bba9f4b0e0c1c38b9c8b7703cc2dd4f93a4164d2c2aa4f8fa8621c2a7c4c4412bcd116622c866c9f0317240414aef84f20ac228fc0150a3e48124eac3d515dd02a60ab89d4813302640544f798bce303a69dc639121620744f48b01177124e62f285e717f919e64ab8d4d10a2523440a873f0cf234ec49c46cf86f61d643674f6f95823dae3ac8aa493ab053400b445b88b6123a11ec6110a0208f214cc75913a903b618c82991be6199407641278026002c0934f6382ea3af26bfc2351afd3d86390879a869b08cc87d42c187f604cc1a681cb10b242ec3bd8883115e0b043f24c5187b231427a9d4ef16a102a605480169e870f641ea8a369e5f03cc0c24a4d8bd6179c5264f258e1e1c243364f1da45e3a6276fd4fd02793b6e33292169d8b16a42834bad8b4a013229bc7550a6d29065208bac874f0ffc1d34eb388761362755c3ef2aa929063ac8c14940b17a431d911527b10df65208a3706fa2812429c85323413a4636e8e9129593a96149829f07a13a4634594b885831c84160434d87fa0e0c09981cb10b2215c85d8883112e22bc1a64e8f87d21e62746c3ff07f22f5a3d7c7af22e136ee6dd8bac9ce7187453248cba166187217dc2fb11951a9634286a49ccf4f448c890d89ca719347a5402f87d600ba5c6c6110d3d0e9e1fd8b8c85830e9c1604799a6c61e6271ec3832655087e10f8fdc9a2b4c2c1e848ad8e523452017c5ff051210940178077881e087403b919c897f22b425f48db8e52140446d430f8e020c3a17fc2ff234538e62d78f7a9c5f0e841b94e1f87fe0f5c85a861c9c2f) (ReplayFast.packedGroup 6 0x2704488862f100626bc48089031216212440e89c305da205447c82e10da20ff41d194ef071627f2368c9bb138a0de436849c59ad226ea40ac9031092240438d8f8b102a0de43688b591aee3c1240ac90b103a2714782881514352716485881d07b250e24e1c2e11371270616f80089363185448089b1217634b452149bb9aee37145a649b987423d141c4c3cf071248c24dbcc3d27b22d724d9d0bb23462f624d8c901120642ec42491a31aee2cda4d7c1e90c2a1d724d6ce871aee2cb24d5c52d16a926a638084be934b30ec60e823d1769268e3808c3a932b1404af247e38c2a1f8a4c9c4090f5255720b0c6f702c125f6308896ba22e1d72499cad127b22a32497cb9727b22c9a494cb631f8628aa379c6f3094908463b6811f042123ce5108d77163923be5228d7716750a46148858e91d7508c9cc46f38de60f4246dca2b0e5229b246ac6110eb91d0648088d7256a1d020bbc1771615227e01b8f9a813347dc04c485d8bce386240dc1ed11dd1cae1f6872a8757079c1d5480f8fee35623e4c2491b311d762f3881a8e8b0e1c69a47418a02441a0b7c16f24710c961928fc0843b103c10e473d8ac2227a0fdc25703f51c9e0f98fe68e4743bc61845d987fa43aa114c40d045105062ec814086930dec1a4433b8f520cea37fc6751aa91bc61fe8cd48af3188c2bc46cf83d2331a1e6c17307991a7e30d885c8cf30fccaad45398162120a27bc3fb07fa2a52276c3fb07fe0ff454f44bd87f60ff454c42c187f22f6a0a2c5e907b620ba004c63f001104be1fd83ff1701035e2f583d9105d032e1f694230f9500265c7800901ae032c097873d025e1fdc4f38ad50fde45d431487f717ba407c05c82c0825f1fd43f7814515ae04bc5f9442f997a1072097c5e7025d10b61c383d50839051656789e1028a23e430a91750c52301c5ec8bb105fe1dec66b4145959e24e4097c6151025002606584f7085e00242b080d716fe04bc0a28b7d0c2a10b45c98a05164510b630a863b121620745c9881507160b8c571414596fe2a5454f8a9d07fe184c1ed863b140a242c543881d17120e2c1718a74825f26c44d9897d0c2624a431d89011206242c4a5881d0cf102d61c383d501f5002621780090bce2df2004c42d09da0ff430a842f019618ec485881d16022d942178b7d0012334406584ed085a051421783fd0c2a18ec48090bb039a04bc6e0804712062394468909f12521a8c3d4819b093622243a280b5170910b621789ae828b10bc27b8b94801310bc00485eb0bce2892004c561019610bc27683fd09ee2e5400486150c762404481890b2176212440e81cd0b2a28b2004c3fd0c2a26a44b585e7213e18ec6e089011206242c85d8849103a073485895a11ad2035402381450046021c00440b58bce02d4391842d097612f437b80851be61df43aa80e70a7116561ec90b102ee50e2217c4f701ae032c2ca8f790fb2179c55d442d885e10b49d045958d3e13b227bcc070d9e032c27686150bce18ec3788901217634b43148b6f28de1e5439083fd0c2a179c31d89012176073409688d70336126c27b84530b2a144445383a912251bc64d786cf89da179c34fc0b91b8113b606b8abb01ae13b454d419787f6065a276c5e701ae032c27683fb151e0f5c67444ed81ae032c30885e70c76242c40e8985062348941718a8085ef09dc13c84a48497101c81c410ba2aa042a0aec38309d904260788d8c81bf0fec32e87c881af035c3fb80df186d035e06b8b7d01ae037c0658611181a17a41ed869e81af037c06580d70212092c0ae83110bce184440d890b103a2e4c1ed8a050e662c9c58e83ff213e32a45c4840f02c61dec4758b1a82bb0fec0ae424b8212032c06f824b0622179c308881b1202242c46b881d05ee1b3c50288da8d9f2c945b8852987ae51fa188c993223226c2125c1090196037c188824a8a2b354c48543118bce184446a881b07b60f5c480890b11ae207417b90ab1671065e38081968497179c308881b1216207432e916b133d042606580df01ae179cab08c7d28420424ae8815d04960c4445b88e90c790c465808b610e662d9a125c9b11356268c36789a482bb508463e85e702ba179c3088e1910363edc485881d16023ec421040d78496158418880d70bce184440d890b103a14545178a310de20f6c1ff909f19522e2420781630ef623ac50f45158bce184440d890312962124480849b0ac206648588dc51d0e03a45c987a7291a51cc45386ff0e821454497875c81af179c4b589b313620664308849b0f5224a484f881b0e461c9c4808903114e21244a5874521625234a3980d70dfe14a440748db8e662c7246ac3fb0bce33a23e4c42107062cda125c5e70c22206c48088d705ee242c40e824b20451bc651787331441092e2f386111036240446b82f71216207447985e70c22235206fc0df0496131e3fa8c3881bf037c263465d87f653ba263c0cb098e2df452883d90bd62e32263c24b0196179c308881b120621243178803062226b45158dc51d0e2e1447c8b648623179c308906d14d1092e6038af90196092c3f78311171e45d41fd89e114d211665ec8b55070635ca188cd1b0f161e448b2841703460fc42638db11e4a1f247f286030de24efc9ee83170561092e2f380cb0c22206c481884915f2092c1888a2d1aee2c8a125c5e70196)) (q (ReplayFast.packedGroup 6 0x6bc07883a887df09ec4d9415d8b2a05740f985e7001214c41f78659185a183c31c8901120a242c85d8845103a570433c8529082607cc06281d7218204b42e291ef01ce1f140c24529952614a455746798c1e07cc31c890b103a574434083830cf11a0659d865d16e519e630781f30c722414422882f07ae0f6c59d8b5f026e539232cc6810cb23e940f985e70d9e183c41786390bb224144228cc1025a1404a7286788d9f07cc7468bd7084222bc45b90bb11d234b4565865b0c1a1d72340c6591f4a07cc2f395d1185a183c417465987ae0f5459843ef8bce1a0450f83ef03e6028c32c860f0d9e18e4482890b108a20743a294bd0376039c08387bb025a0b8c0c290ab07162bca3a2c1f321562aba32cc0a307de07cc5eb86590706493461794bd03761ccc0738107116643b43dd4681943e3e940f985e70d02183c41783db07aa49345dd468183e62ebc9269561185e1d1460b45318b2a05740f985e7001226942988c2d0c1e18e448090bb2b822b5c1e3c0c50cb60e9466085c50ba2056c19e83c68a6314c40f985e7185a183c31c89011206242c85d894b103a570434083a5125e182c8858093078d24be0f9892f0cba45ac5af49a5801205742ca853103e6179c616860f0c72242c40e81f3134a0b841d1838b162526960f989a516d20e1c1d149a587f619745808b308d032a4c32e8a9e8a6307cc2f385310c1e18e4480890b21762074ae089a503e60b8c4fd85cb81460fbca5e868103760e942e5810723ee499a4fdd225150926969269561134914c60f980a30c2227ec2988baf255a305c631890b103a0b8c9128b0893f70b7c1d3453183e614c4580459582ba29c40ae80090b2a30b40f985e70c1e18e4481884902ba35dc5ae45158c1e07cc28a86388b2b179c2ca8c2d0c1e27ec4fe83d90df2287e16f95d093f7183c4fd83d914e127ee0f98639121620741fd84210f8b0e0c5ef459583e6179c2ca82ed185a183c31c8901120642ec42495c1143e1f143d58a9513f637545184a958f560bb40f9862f07b2532c54a8dd516322e1a54ac2df153d1f162f3860f143e1f144fec2df14611f162f3860f03e618e448090bb2b82287c48182ed07d218bc54a89fd0f8a51b46ea47c585da2e5c3e28ae4952b07cc2f38a898c1e18e4485881d2449287e0f98639121620741fd922514e207cc31c890310920bb41f483d9216220bc0738379065a081458b49fd85da27ec56c8a850f8b0e3c6a3459583e6179c2ca87c50c1e18e4481884905be2da47e18a308f8b07cc2f38baf14ca25f4743459583e6179c1fd85950c1e34ea2cacbaf1a0229920aec1f30bce2c9469b890b103a0ffc3e28aad02ba1654a7781f30bce34dc48088ed19121e141ff92fb13fa184c3d48a891bba2ccc2898a1f163a0314660812d0936317c98c84f518e116560f985e71a6e242c40e83ff29de2ab43e281f30bce34dc485881d19121dec50f83a307162c841148ade82bb07cc2f38d371206212464487850b2a05746bb8a4282bb07cc2f3815d1a6d16560f985e71a6e242c40e83ff29de07cc2f38d3712162074912859507da07cc2f38d371206212450c8ae1154242c41c78a95169116560f983ff0bce34dc485881d0b292c963e281f3164a0ffc0f980091ea5287e0f9885c8f8b1f145568009249a30940f985e71a6e240c317880314d223e45508c188f8b18bc0f98009143e07cc2f38d37121620741ff87c505c60e8c211838b25e51f160f985e70f892c962f388b711d234da3e2cd370f8a242a585c94b10920bb41f48b07040a0e3c197832d0eaa039c42890b114c52ab65d881f30c261c9c298c8b711d21d721d4c5310752366a550c8e51092179c28980f1035e509c256853086631dac1984a9581ce1dac9bc4a8d984e297c2968b4e950f002461249f393e63a1c5504a758a021b32103c5010f0a081a510cd430c3a2882517c50121452896a158a248b5b16b47bd4a25a4224fe250fd24d2ac21ffc71c4a0f98564f645a845638ac6229a502ca190e3a29ba4fec40b0d9d279e6a18aac8cb32f5c32c8aca93af101c36749cd915e53ba4e2c3ff07f22f224e0c80522e90dfe1fe8e3c82ef0f642f5861507fa18e4417817720b100260048c0683d30dfc797400983d218ac32d80088cf318443ae867912160fe41c1928082bb242c40e8a1902ba2cda477c84911dd07a60f489e0933b26746bb897493771fdc53949b7951a1c0456849b3881a47a233ccbe1140a2cea2cad579084507a6004862f0b2a07a43f789b30c521054a0187e90e461cb439786789367131c0f4c1e9159d26c69ec8ad4935f02fc061801683d318540f4875d135e07a430a89012176468c485881d11fa270459b49af935e00242ca890121760b7c857812d081a068431789b30f560fcc4db82ed25760f444d888030f2a3f5c16a8ff0936f00240f483fd05be242c40e8b0129de2cb24d9c1e905be242c40e8903129618bc4029175136e0ff42df91309363182c9ed845701951656004859505be2b3c30a87ef098e45d448889b11366211a4d8c91114d235dc5aa46d1abaa30e22cac9c10b2a2b3c488861513621d722cacacf001210344e089110c2a1b443ca8fd70eba24042ca90bb215e04b41668ff08b2b242c40e859507fa2c0440ac8fd141d1656485881d1206212448090bb0b2a42ba368c009081a) (q (ReplayFast.packedGroup 6 0x416179810525a92dc60f184d28a6f310c29b4b6d8f2e0dda5b4c18302f23bb25b3c99312b52d96a0e8059091d2d8e8fc95ab258d2c762078da88f173c6c4c08f168ec3166c28b82850c5236b4861878b0ec22c725b0c5090b4e48f213ec3230f9508a63038229071e2c0413e95b28ecf1decaef41ad87f20f5c20e81ad116114663b385190e0e1c343b092c719c906b60cc81ac9693181c3b5811f088649b20d6c0ef05d206b259dc3ed19f52cc66bd93df09b92cb628480d0964b0fb4636911f28b645ba590c67727ad2c7e303839105da09f4ad99391160208a213ec3ed082a1da413e4767a4f6146470687670e5e33923c6d2ed0f1914de26c84db0886128400b44298c0e1c1c85687c7085214da58ed4f921690c3618687070e1a430c65687631bf90c3630395b324f6436c3b4872f1b590a3e0739126850b1d9c7c441ad911a21240d881ad06160c342dc828b050a0a3a13ec76316124b1c8b7827d046a508a58dc12d1617187c0e64b098c0e365c13e874c96031c1c386874c95e71c3486d4a1f84e2197445a95129123182c18883a50382287a266c61f099900c61f9860b112200c2572c12d0c3e1bc2487c90f28310c760f1831c95b70e4c35d47998f32468229cd0d12836183429c4099814631ac3dd814f01312b2e08681bc955f31dc0c748b987fe22e2556d0d128361834554c0b128292a864018a1e953f17d46284a978e6e367a497c3d9125d09be1379521226d2a564028a8c95274b143f64a8d8c5a105ca8f492983c624a2543c0b1197e0642542c1030226005a518c60b21ba4f1450fd3db2712363a502c59b225527f63c289be93f71a0c99649f3a9764f624d8c617280926b605780d093571fac3f492ed0d6e04f43cf8577286126961f68c9090db185c24d84ff10d91b1e0cc8e090a261b1a15ec2bd115e26561fd8994855b1d641564995870210724bec2e91a7107061f591ef020e30fc0e0492faa3a0e1453e49299aee211c85d8de8920b0bb419a48f38a1a4fea472c5f52b411c3e9e582b08d0f0fc438786870f9d20fe25288ce8d67125c359848e90271c846704679999e01fc33c84a482334a741d292b702b630fc08c8c6a90170c445128cc0853754243b586ed065e0a6c86547d38c061dac9c8474181be301a34fc81d0e4d037e31780df0fde131c3a0869f29ea1c8a34fc009184a179c567863f0d3d1d0606f85e7150e1f4c30787ef03e618bc3918a6911f230643a08dc48fa7183c5348bb10c7e202a3e2c87f244d1e6685e83d70fa51e4e01f8a008e832124481863f0c6d1cce3cc83c521c51cae4ca8d768d970b7c5c746598d960e6c76845318a02204a28ac1370f0a43a2188c3a518aa02f46b18c3302360ed404e8c3f29ae4b520cbc60f0c710576064910a81bf057406f819715f2037c0cb81f30bce002428a860f0c72240448590bb103a570418885308b2b0e3ca60453183e62a3c32e8a9b244a0b8454043118012037c0cb85150bce183c0f98639120242ecae085e703e618e4485881d03e60c4228ad24d0bce2d44563833187ae140441f419783e605742f380090662145431681970c1e18e4481890b129620749ec81f30cba18b432d8b92832f07cc32d8c2b032e2e2a28ac1f30bce145430786391202240c85d894b2b8226c228ac1f30c22385c61543318662057400485150c5a2d44298865b164114c62f381f30c1e18e4485881d22d62d6a28ac1f30bce2d443078639120242ecae08a8e8663037c0f980090c5e55840d7c5af100a3dea06fc0df035e002453081f30bce183c31c890b103a286432e8a2d244a0b8450440df835e1454004853103de240c424890b103a037c0f98d7d01ce0f64a3f8dc50bce3a1c6bb8331244a07cc6bb82e115c10cc64798b1b163e0fb4912876b15b60e3c9bc40df83e635f40738dc51aee0f642f383fb0842037c4d68b4906f20cc2298c1f30e562d4228ac1af140a06bc004851503e6179c3078639120621246bb81f313562d6a28ac1f3151906be004815d0a2a07cc2ca86590bce183c31c890b103a240c472884912021ccc3a08a6907b206bc6be947f01ce0b7c1f88b8316da1dac176853106691d062f381f30c1e18e4481884905be24a2399c5950bce07cc3078639120242ecae08ace8cb318fc53485e703e6183c83645958a02179c2ca81f30cb229822cac2df17151456004815d0b2a179c30781f30c72240485d95c10a2a2b54317880522ca1c843a045158c5e20142ca85e70c1e07cc31c890121765704485881d120621243d68733159e068c20b91651a361adc28a879304ea3a3c2f3860f03e618e4481884914d23a1c5d84793827a24a45b682790ebb0fa493345158bce145232cc3d91719165616f85950c5e201468d91650d6e105c0d187ad0bce4bb409e929d0f3e198c5308365266236ea2cac1f311aa0b7c3c981f31216207439989030bce1d7432c9225161616523c9c1f3159205dc531475d83e62a5c0bb8a288e5725f46bb411d85da0474956920f071e1caa3a2c96b1aed1b3e3178e388b2b240448190bb10921652340c293188919e6a7e92de8cb3179c5b58aa9049714041254595a34227ca294c2ed08220e3c2944531840a1eb41f4926704ee104417681a327ba083c106874d29ae4b7c7fc8cd28a53390ca118793045e45ba1d4c0b9288106be0cc85132996) (ReplayFast.packedGroup 6 0x17a42f28ac2857b2e3c01e850f184a18bc39187ef098e18a48ba8acf080e2f642d08a690e0a301c1ec87ef03d6131c31f80b91252335c5aa877b05c60af4587470583d618bc39183ed098e1fbc3038ce70f9a1c1c5aa80cb10261e6a2d0c1eb0c2a0fb49ff800913c24c84099838301ce326a287c03d0e0a07ac56381f103d618bc2d088050a1e27da2d0c1f103d622444fb450f8c5e0fac6ee8cf90012043c9f48d95013a024c2d0844b01522fbc0c783950dc2143c1804705917a00f45c7870514d224b61ec8407285a468245ec03d159d22262818ab28e0b1c1444484331a66257a382c705117a377420386151259257e3a089d8925b304c2f2919907ae2d4245ec615125a22f40878d2727d24c8ca74809d012602a431c818f12160de4aeb48bd880e18540048787117924b666884070c2a22f664a88af120253bc6318b468e0b2b1c4488705111334cc44447059bba1c1445b88e90c22318c6278c1a91234ffc444c43300111c161fd94ef151d1b960878aaf27d114a613f942283c310cc0f042058bd22bfa0fec7b3040a091414184a7126e1c4c2d78f751e2a19f40fe886512461c1437286e721b614a47bb86b902d61f7c68f8f5890a319a4a8c47bba6b24b7a3a1ceef030205f474b4733866655ec2a4959e8c5b382c95f92de80fb4adc3168417258601f421392de827718b420b813b25be1f5c97546b7933a272a1e4c5030c690e063c28a4286870fb469642b588120ad204ccd13125a3aac08085c9013100f601e8bb082134bb403f94b0807b00f45c740d98bd2065a01ec03d01b22be40848a8d0fde18441fd834314d10a3e0ca839505c9042610f80d902122be41f683fb1a5a43d43b582e319f60a3c308834312ea298450481f315110d0e0f88ce0851f43d43b582e30702105c1a1839f051d0e063898af9253a32245e49344851f029c38990f503462f5a084c21f01b22be4aca83ed1a5a042453483fb03e217ac97e8c24821303641f68d2d15f218b43d681a314d20a3c08489e0851f0fec3038c190ed6542428b8d8d09a20a3a06cc62f152a036410fc74113c1036606c83e9082e1eb40d1862f100a1c8c8b28d1b0d6e1ccc8b2884f0c5a105c3d681a306861d0c9e182e3073e0e041e48a4314120e0c10f4381873e26fc4c88381043d0f261fd8c19117a2f6206cc62f100a459468d83c90012036408c8ede879318bc39183c88eeb13f48cd4743a2be127c7f240d981b21d0437cc7f713c503663a080d912e504261fd81088b9714240608c6b18863aca1e4c33b0c2210cc1fd957914de25d42f486f8876318446704343882e53847eb8c930f2a058c7f8838f05b10cee30881f1020f0fec670403d807a041c61c42eb8c0e1c4c59d42bf83e256da083c107249a29a431781f11006339c42e8c06820f041c26382bf18710a361eb828c857f4ffc53493ff0c5e200c47c8cfb07f607c415ac72925f5041e2638107056a1d044f242b5856a4ff453642b587f618bc4f28b190685041e3178107100623e453493fd18fa22443a089db0b5e26fc3ce87852129041e0f88e1f16a903660f881a907f61d044cd8a9f139500f63178775079207c401e80e514d1028e5278bd914be081c52b403d879207cc4f283c903e207cc15f862f139e20044af800912e6172c68980a3297a041c3dd8c6b29ce05b401e805701a20f6c2f486130f5207cc1fd862f0e6e143c233861d0e52256c4b190751ffa39947458e131296207427795f5056a0ec44448851083e0cec40f80d90e860baa4afc84f12e9120e5108e72879318bc4008a9718710d0e6c680f118390afe69b81f303e20afc3fa87f7137603944f542bf83e20d0c0728a71068603940f88a1904e207c41a1861301ca55e41fd862f07921ffc530861d0e52257c4b185390906220c40e8a430f3a0afc8e387851c360cea1e4caa928310d0e0f881f3068626844f5897908661c744e8434383e207cc30989cf0bd20d0c4b4843314ea26621a1c5e90c2607cc1eb82711a7200241e48ddd0c3a1ca44ad895d12c2258c241894b102e23a440e93d9238e27244e383790a2618d42748c5f0ada04b41a1877b23ea26f21e4c1f103e625b41e493d89a7307c40f9843312e9273e309897707d6377467c94e914ea273a69bc62f0eea34da072d0dd27d2027404980e49a6f34dc5ae862f10022a5a5b9cb730226054c0c84d379c3e30e2696c7ef1a5934d61eb89689a5b53cc2634cfb8bd642e2674c62f0b663dea50eca1d1a8628424cfc3d7133d33862f58dda924b0ff44924cbf81561d2c67c8101076a4e9c65f44df85d2100443d84de99ab501c0888aae9277180449d498b93160414621492f87fa24ba669d2351661331e9628661221132fe00b80bf013524960f3892498e331c47e582511f4132de1da92929953003c00581709913033495b4c7184ae09247fb4c5198a209641268ff498db09ac1d04c5580a245a46294c51a03a09447ec4c45806e113260bc00d00162c325f9c00d291d2f6e171871a97af486c3408fc89793036c8f34951a7de03423eec51512a21f725ddc0c9256d2ebe9e582fa869717342ea8cb706951c3eabe870e972f0bdc2f04b8d83260c8c0c84b8182aa2e025c4c14b21ad2e060a5937a96e750649a08c6a81cb43942e385c503b607641de80c118d64ebc07245158c321452497c1e3125d)))) (q (q (ReplayFast.packedGroup 6 0x131c567830d0e5e16bc672816b1daa04cc09a8bd2805300a403382f903fa0b843708f83086602ec1148d1704b2094412b8f451e623c7c164825a8453281c5678177131d019e0148f7b0a123dc405d82f903fa08a429188f9086e16647aa806701860324169856f0afd019e0108467094e10c4462882905c2142473a80d1007e028461a8067045609747c195f9090a1b7c7b282cd09ea3e42115c39f02d63d140be8edc845300a417c81fd05c2119c68b8d19086602ec159823501920b2c16282d31c7e3cc47c880430d4e08a419c89b3044e21d41ba87b1266a3c7c126831b1e8908a6367839f045208ac7a242358d9e3dec17085091ee2129c73a80d1014208d48ba833f04ba3e0c24282f084bb345c12c825104ae3d147988f1f0466097219fc33f1f061214981857e867f12347aa847d05e313a47b242358d9e0e7c1148f4502fa13ac7c8898f059a057a114cf7b1dba08a42c1857d1bb10236438808c845333ec567905908163362014c0bb05f207f431780290f0e0bc420682ed100620141f695090ed61d9418682290fa618443838b0106f2246c33682351fe204b45fa8217066a039c19f84c50bd613546928d350de113566518970898b0ff482c433f867e17ac4fa433fab5a18e2178c02905f207f416a80bb0c5e200c402841507da54243b58765061a1c1c5b1816b0a360b841cf87d3078a0bc4336833f0b6623dc00b80c3298d0cfe16a8509067e030c0648b49002d0cfe28482db01a208dc62142d584f602fc25080970105088628491a6805318bc90380bb05f207f426285af19fe0cfc401880507da0dbc5848221045200a2110c2ed081a0fb495d89b3046a0b549b795ff0b9e23aa014c3ed06de2c24176840d067210cc15982f91fe23ca45fa8217235a3c5474e833500521ef47ba867d008609244868220867f0cfc17c82e103f90cfe262862f100a0be40fe85950c5e16bc05d816b1daa33fc1f6836f073e13547bb833f0596446c73684f51eb10cfe31785af1e723ca419f90ff02fa262226ac415258e0b1c9b144c585f207f43178595061a20121b7c6610cc62bca1a1d13d05b50bae9e59598855711bc831425b858636d2108c5610f3a084431785af212908464fe89e881770be40fe8343018a1be46ee860b0df223e405d836f0c1e0be40fe82df0d6d057e392933f055502ee305836f0ac20be40fe82b30176091467486cf08ce148c21b8f550ae23c7c12d82671e623e0c41390f7196502ee17c81fd082602ec0eb411f8b8a173c20981a3023e08442ae803b0e2e0c5c95d40bb8c160dbc2b082f903fa18bc37c88f90176057c0ad82df18860baca6b811f088613142848ce8898b13142d9927c81771be430085230c160dbc2b082f903fa104c6f3839f218233a47a285d108ce10dc28484d51eaa02ec78f82530ae1131626280590add1c1673a803f24c238fa37cc60b06de158436743438c5e278439183430e811b5636a86d70cd91ade3a090f313ba18ec48188490d6d182e17c81fd018a4adc2ca45b78e3258342f045958c5e200a1b7c36f184915be21b91a709b2119424f86610e2d131621b91a709b2127c76d87170cc21a14966436f85f22bf40fe433780b218b2175c27b24890a7614e81fc837750d40dd429d83e6278214dc5e90bd625da0fec2bd0c1e2e3c01e829b03fa0a7437c83fb113a278a14ec62f0e460a7417589d702ee17a453542eb92be065c485881d0e0907f64f0829b057a15845c7803d0c5e0a743a0893719ce0bac0fe87ef066e101c4eb8d210bd6179485d8a03115e489219bc891032e240c4858849103a48944f68dc514f50a76427874085370af45c7803d05360cdc14e86f907f655e421188af217646844c1429d866e18bc391829d0bd217ac4af8a1b080e565cae0429d93ae0a7219bc36f0df20cdc20384c51bba274a262c60f0bca4664102899e86df0cdc3178ddd0e46101c69090bb120222bc4eb8cb10bd219745a543378fee0a746ee850e853b065c485881d15210a6e14d82bd0ac218bc263880313210a6e01e829d07da0af42b08b8f117a101c19b82ed08220b941c7829b071e104417685610c5e16bc2b784c5025a2fd48d6931504b60dbc3bd94d313a513161c78f39048a3b542ca825b04c23c547b9801f164213122b7c38f0ac204d476a8bf50a5346b40b743378ac205ac172852911f21fbc2b784070c1e0cdc0e69059217617ac457865d12d115be2918245080e183c2b0862f0e82275c09a8d21094e16dc76a88570b66205c23384370ade3b4c0228c348a5315840b5862f0b5e3b5409a8337827e26fa14dc6032a121dac19b8c75065e096cac6836f12b2365c5808c7305363ea214ec3ed057a00f40d0860b159e14a43f78d8f27b61da43b1887308223ea414e86ed0efa33941918b2490e7158431787ef11f216bc0b58ed5027e2f62294c03d057a2e3c567840703420fb417289971f520e3c294958d226e04b43bd887320b114a61c782ed07da096c116822f065e0cb42949434932f377420384330e8224e4307863920b2242c09f881d11fa265a4ccc5eb0751264647c86ce901318548d08503101125e63948ad28497179c1254291a2520a424b9ccbd0cb9257e2f485eb13f122462f585e513e11fde3fb8ad090271404527470587f6108c8b583d914d518fe2f485e5183516862e48fa28a1f) (q (ReplayFast.packedGroup 6 0x2cf211ecc1504e20ad45568bce840f308c5a6871d1801041e00e80e5007a184430482cb020e0afc14c410785960074072803d09ca18443048271057e041c103823d0e5214e45ea410784e21794083823d14ea0b9e5568bc4847b303c11e8c3c85970074072803d0c120afc5be823d17250afe00e8609001218bc55042b587aa0dec1578c23190a300214cc5e505321874366895b0a02252c6f68b4085332d7c11e8b42840f0decaa88299119630ba083c5e507aa0dec15795510532304451788b681cb196c66080c50b8a17440a78149187e0cf456580168147120c5108a28803b0074051875f1826041c051801d01ca230c01e945317060fec3078bcd06f6035a083ca59014700740728a69118600f4a8e88491162514c3af89031962028a00eca69040e007407281070bd60ad45c24107857e43443068a69040e00740728107170d0afe534820701ca57441d84207803a039432f8cc1018a0eb40a78149040e17ac00482bf05960b9c5e58bf9168a3a3416b42e78bd60b9c69589011206255c4248d432b422ccc0448bc085cf2d345e88c0107f20b5e1bd8d6685972e645d58ba7174210143c285011a390afe2f586111886034427e863b121620741ec8d8b175627542548bd0840f297451f873d14a90076072801d14d200f4a8e8849120617943088638814727545b5865d1669007600e8cc10292053c32f8611075a031407280a3040e0afc165896b2a390b2e004874516510afe6588ce112060ffc1fc88ee840f271467040a38c2217940048c4301a213f431d8903057e21241ff83f92a3a2e7200eccc10292053c32f83ad018a17940728009003a028c103401d8c22002462180d105c213f400e863a855f0dec45c429b96ce187211ac38114e1028e3088a4b102618d4480890b12ae207416580a3148a0dec1fc86c0840f28d401e8a3d0cbe0eb451b8207146508461388aac840b4bb416b40e583e229a200ec9011216255c40e82cb07ae00741ff841f055e0df200eca0d148a28f41fc87d4801300242f585e50bce03941088433003a00242f585e50bce03941088205122108463a0896d1bba271a102c01d040a37740728009042207cc14d421185f2039414e88c3040a18bc58c420581ca007400484330bca17ac0f9896e81cb00242f190dd0bce17ac52882f901ca00f411a40e5803a002407285e321ba047e0f5958a81cb0b542f190dd0c5e230c32d8cc1029e05246218cfb1632047a004c0e505ce1d04102898501ca0b9c17c829d003a230c00483c70e82251a004c62f10060394004874105e2377410889da85e30394653801c8143028459642e781ca34e400e42af9a862f62072c235003a0be401e8cc10292053c32d85c5075a031446180e50826505c31782af05aa310c8728a85165a034497c84fd10060b9c08f862f0b56184431a8e5f1d9624040d582f0823f053c54290e5029217442e285cf1276110c0c5855d09ba55ec193811e85e31e74308862f0b5642546f28de31d0a41a453084ef0ac50b9e40183ed16322cec3e585ab09960654190957a8597287450a42af85f208d401e801d11860eb420994171982053c32d85c5018a039431782af05960b9c38e81f1149d0b2e38d879d059607c45318a730702001c7828a5285cf07c450b42cb83e2286a157c80307da2cec3e58457227a1d8c3b4931119060b6a11ac235055e4c8c9ff820515aa1c7455d42af803a0814ac5425d995257248a180ae846b2a3c102c1eb003907de654818e803b07dc17c801d117907de014825d1a4e07dc37a823483ef0814014825d1a4e542437b876b07da00745c784070336045c2dc85eb143209c432e83d7143e22bc2a781f705cd081617c801d171e101c15e860f0c724164485813f103a1974014825d1a4e0abc1028a1084bb0be400e803d159e00a412e823528b2561a12ec2f9003a00f4165825d00524ffc4fb42cb84ba00745c7802927fe08d42f2897314250a3632e88b50519097617c801d007a08145674235803a0ea45c74205803a26645c7410f8bd629a200ec029046a0b2c12e8205003a043c1709564821f00a4087874b1162252c4998ab885970e443724205805208d4102945904a5081612e8204858b17a42f28b4a840b08145ad425d80524ffc11acb55003a08d4567425b8e8a2f1211ac23514d1094e1eb8912846b0f8c2f58912845717642114229865e000c03241fd827e1bc20a3c1472a2a3eba0a3c25304b23f32032c2ed274e2a140d383ee803b00a466088c30c5e00740c588031ef50076170801d07da00a4660814f0cb6174c2e288c30826068c3178065032a2a1413d81fd144d019600e83ed0052196c2e985c51982230c2099417018a068c317818910062cec47c8f450f963a9c11585ab1e3e119c0a38f55090e4c3c068401d85c2230c31787ff1ef600a4461862f0ffe031473a803f1e8a0eb420994170f3a010432d85d30c22330407281c503460acc0b981891d4e0074114822b1e3e094c6d28ae1140e019431c881f120620c442487f10e0908ae73a8327062e0f4499380d1058e45347c884f51ec908a67538f451f2a0ccc39f89091b263cc47aa911b2c0e11ac7b241fd865223ea014c2f903fa0b7c01440bb909218448e24067a17a23f2014c21f0c5e00a439180290fde02ec17c81fd0c5e0fb447c87cd0c0e0dbc38380cb13c2) (ReplayFast.packedGroup 6 0x14c21d3c71326890e066f08a6886ff4ff40a941ef83de17ac88b8e86867b00244a3433b801227820a9c009043d035e4bc8a988133140c5f8400980120b7c5c7809901ae17ac05c8dbc81af002406b82f902a62b3a06bc0d70676026206bc009067a0dfc04c8a9b28a607c406b437f8c5e200c39b8b8f013207c48868f9086fb0e640ca434ba1ca314a19fc7df21690cf60a98aa481af02645b783f906f6184406b433185361f3a194c49b09f10c9e0f5956284970f549ca409994d200244279133249a0b7c699832701320ca4198824b17222e0c36988d486632dec6048bfb10a637b2194cb8f04962e8a04cca69001202645674327864e07ac56743278012026453440658722019218ec6010a6d0c6e6a88e9c862f4f44387430b87fa0c72178c3c710150b9e30f8c8c85af079c1bf423d801608f20fec01103f9053e1ea814e8597000c752417783ca05da162c3b906950afe0b98028853b0be414e42bd85f20af206fc4a701bd0ad60b9874085371eac3e0402b88d600aa14cc3e10b810a361f8854684b7069428f4253890e292211ec00f1c29081e6e887e483fb005419e41d5890e37aa0a9c2df0079054635986db092d043e4438194813b2b5c4f38ac680cf54c460c402381b605c2004c00916a900760ac90d68013054c00485e706610026011809d003a07f40a88ac1040e0024011809d03fa05443b9801d02a6043c380806703a907f6004801d004602740a98207021e1c04033814d02ae30fca03877315820756004862f1ed61c6c40290a4821f081c0874151822205420a9c09d00ce008c00e8153157607ac1fe81d5075e1d546ac8c0c83ab002400e806702a62aec1fe81eb174a2ff40ea880f181907563ac8c0c82a7054c0118067278a07520a9c067003a2aea082cd91029d02760338023003a054c088809d040e04149098085047a18540fe8c2a847b2b2454584bf27b10416103809d020a183c61b81fd83d6385a0dfc3fb1539041600e809d040e008c0a98111242602140828ad4813b019c601820702a60f5c0338023003a0024307809d09ee2aec0f58ba503fa2f1408883d72426021466a8379072620bc5bf8da503f20a3204ec02302a60444909809d037e002400e8067040e2aec0f5860f07ae18bc38d88051f16299c0fe8bc301aa31dc61f89af0466064465b805d0b4e210a103c023278a054e0a9806703ab24e4129414f87f25782097c701184d04164d493d881fb0fcc9ed87071125019e0118cf907a64ff40528d2f020a03f430a83fd00ce0b1409780b12819019e67c83d327fa029469783fd0c2a18fc09780b100ce073a097c77501a103f600e8a8f003a008c69793fd0a1e041467c83d30e96040407380ab014a03f45688009157e2a8c3ac84bd24d103f600e89af01a20b8427e80fc821f007456a410583d6054a07ec50f0012041407e895311d22afc3089192820b2a9c5618a830c22464c0fc83851206242c446881d03aa0c2a07ec0091ede1eda06ac14b0209011e1708b0e8047053c1038153021e148c30a863912162074481884907fa41646de8173025e011c00488152162568401180d501fa01cc4a642118b4e1f6a0fec37b03f9081e0a98a69042230641fe8206842300245d8420781ea36320a9c01d159d053e00e811e825f0f5448940e5887a156c4a0803a81471e8496f401d803a081c051945317b2007443e80a3118600f430783f906f629a40f880d68147028c00e887d02a60394526814f00123d0c5ea83ad0c220e9c35d8379105e07c45328a15042228a2072c0e50c1e053c05183ff025e07c411e825b2a0a2174591425b967e2df413882e6847b0eb412d8b36825f007443e812f143228b41088a42825f0eb452140e581ca183c0a780a3003a07c45ef83ad0d760de406b8d2b07f604bc4819585164d053e0a7801d040f30940a9d419018202f4897815302a3166c0c8414f803a21f4004814f1a86257444b82990e7a07c43c28cc1025a22ec51d414f87f2028c00480e503e2303c5dc82d716b9039600e887d14e1028e00e80090c12039401e8151040e028c5c58c2d17aa29845a881990535028e00e800902a2081c0a780e5007a182415a879d01462f643d9862f0f0a350c4ad87fb1c3608f215ac01d0c120024072803d02a2053c051861117be0f842f487a705d210045388b5d033209c443d88ab120625543dc87b70dee1d545b083c917ed028e1f08b9501462dbc1f08d430bd2256c4b0894b11d243543dc87550dee2d8430783c916ed028e30785610bd2028c4ad8961129623a43dc87b70dee1d545b083c91445054630090d128360e940a88adb0ba202f44c5810519a6005c897953a829f00740a782b51856081e31581530b36145c2c89241040e3e9ca7c42b5803a0024072814f172600f43048c3d14de2f740cc84090f520ba46a1895b10f62d6a14cc107007908f64c98b54829f002400e80e50e6e00f4304862f100608f40a7823114c207c47c8414f8f5618040d1814e847b30e40838bd8829f18aca0b81530b36145c2c8924122be0ecc35e8dc681cb180432d8cc105aa03942e8814f029243940c48c43088600ec1708b30840f145c487410787aa0aba072c65b19820b542e7814f029224ea00ec1070c5e00740728af91529041e46180e5803a039401e84e50c2218240838b85057e53a4103823d14ea))) (q (ReplayFast.packedGroup 6 0x87c15f8b2a811b014c10f82bf02a62ed2039c3d707fe184c08f919880a7014c10f838702a60ad401e811f0c5e01cc0f48801011a026439388b711d2026c2b082210c79026e10f80990e4e22dc474811f007a054c15a838700e618bc0f48801011a014c56280d915a1026608f803d02a6087c15a838700e618bc0f48801011a014c569408d86221d2c7a282e1072d01ce029821f007a047c03986130e4e22dc4748c63011a2bf455f408d823e01cc309821f070e0f5407d8721057e054c15a8173007a18bc0f48801011a104c06281d719f21d2c7a280db076e049c6d1816c811b07a408f821f00e6184c39388b711d2318c0298ac3032e2af2039c05302a600f40398afd15a501ce0a98c1d03d2054c10f805307aa0e1c08f85e50b7630bc56c860f014220bc1fc8be080a7054c10f811f070e0f54a1c88af12ae1854029939b0ef603ec390803d07fa0c9c05886f1025a0afc31788030119014e0a9821f056a0294039803d023e18541ea838707fa0c9c058809b287222dc47486f102620b5c442817301be06a4159862f100607bc0f081450c7a026407e877d1b1e4f6c34c811b0eaa15342a9823700a501ce08f821f0c2a0e1c1ea9439115e255c1fe832701621bc409682bf02a600f4317880300e603ec9cd87210ef602360b989b91e8a548c1cd407382a6047c10f8615070e0f54a1c88b711d2318c6104053a096397c0298e8500e6009c04682268143087c2b08153056a05cc01e811f0c5e0b5406282f1163a200405085ac813b255c04e403d971e087c16280b5007a047c30e869f12c502d61868a9b023e002414e830d154a0cf40bb8613023e1ca405a433d823e0024186898482ef05dc186cb8f023e1f64162c153187107be0a98c2c83d7054c53841e1814a14240f741af823e00240a989e882ef2b5c0a9c15302ee0b120a9c1af03d6047c317800903c2054a0f5c17703d60b16461803c83d7047c004817703d607cc4bf41af823e06bc014c009005106be0bb8bb0832f17a408f8387032d05de0bb81f3035e05dc08f833c82ef047c10f81af061a29a42f581771bc2340456782c518490c360d7811f043e33ec53480bb81763f0a0d7c11f02a64ff40d742c58eee0b02110c0a509fa222411084a1061a2b120f7c22109420c320f4c11f06fd06be10f81f3043e06bc1c38611189e047cad64197ab5a065a0d7c1ef043e0b1456a81af03d22bf45c941e9843e07bc1ea8387058a2b540d7811f056a0fec21088b3108a24fc94e9421183e04b40f48bdc835f0ad40b981ae858b087c1ea811f0c5e185444282d7058a30aa186d12d0b3210dc22d811a837f0ff40df41af823e18bc49f81ae83df07bc10f8387023e05cc17c862f13820e6c4028f4483df087c18681ef14c10c3608f8380858b27045ee42bd823e213c0a9421f823e0cea0f7c11f03de30920dec37b0379084611a8a6083e310ac1d641bd87aa54020d9d235110e06f20d6c7a90f4e30f20b0d3fd0589047e31786d1036618bc3918c25023e05841868bb082c305843f7862f0e46047c6738b55036630948ba8bd906f607c45348211035a2782108c1f114d206cc6128161023e1d7c56787ef22ea2f641bd862f0e46339c5aa86070c521e645c784150ec21fa460c83a9111d07c6317872327fa047a0b0c11f0c5e1c8c0f893fd14d1047e0d98c250c5218bc39187ef180e087c3af82c5023e29a41088bb1057a0b7ca0184150e5a2d543f48cad02c2234a108c7ef0c5e1c8c10f82c514d20f640d98c250ebe047c5678c0722ea2f641fc837b04222e3c16f8d7316a90c3618682bc87531c343838cac858b4934518421183d60fec21741b38c5e1b440d983af0fde18bc3918bb1058a23e410842c5994e00a2108cc19042218bc39181b317620b7c5aa83ed075e29a43f7860f11862b3c0f883e1180e0dbc3038b1f0f962f643b18403027e4b1c3b394d283cb0624a7f41b38422230c567862f0e461fbc1d78a6903ca06cc5ec82df16aa0b1428c839d980e0c2e1858046858b1fbc3178723082a183c1f08c070c0e30646ba87550f8e1f2c3868b0122f61fa496385cf0a5506ce1d78a6903ca0f7c2f5862f0e46084420a87ef249633ac16288550ef62124aef87e905be06cc396872f0b9e2d5404488931c1a301c386852b258d0b1695e8c1884df1b846a0421184220ebc53485eb053a27845c7840517610846263839d17b218bc2058acf075e29a42f58b8f07f60f2487787ef1bd2215442c8857217621244418817120242c4ad080e7010a09bc60c8603058a084460389290fc62d5439083f122f654f488f42c590122fba137c7ef08220b142f58b8f0f56183c289951d075218dc5d88c07078e0e4417683ed0f9a2c0413783d0873b0ebc53483d9171e0f24317840b159e492c85d88af132a2c3c1fd90ef0fde10f460c88f9073a2ec221ed24b10ae205c09f85eb171e317c49e84e705c61e6c5aa43c9875e183c3f786330fea07c40f5958b14da00f468d9165256e4a74a29877b0e4202c40968bd9079222ea218c51310da10ac41e88d888171fbc54686d08813117c97c805503ad101e87281d8880b0fec40d42ad8a260ab21f7cb3701122f121f0c5eb0e550f2644c889b103223c427d43c78e42139c48387e6876332a484c43afa1de4ff410f90ef249a4ff43f78a30875b1d6429743a98bce) (q (ReplayFast.packedGroup 6 0x924112426f9f0e060c810425584a23cb2105c20b1c21092e04f95cc846f0f6c9ab423384923cb48c18e711eee1bf424284e91ebd089e31286570c9d08866f983f32636442a10fc7ab2b665424467421582e606a4a9542058a160c72004c0090a0907fea0381110b4a31dc0c841f5a132112a0f9d56b219d07c608b81ef8ed615620f5c7ef0e4607d404641e987420f3c1e6819d1d3107861d08255033a26e20ebc059092107560f681e713ed073e3f98a708373168c9e541af8c4a195423d8652835b079c0f689f8832f1e44a3241778b3a188c2834153817a0cdc20b87ad03461e340ad94d70a42172c88a85e10d0a1f5c36d86eb0da9047e3af87fc81f703441708c5280ab0f6453e8dc4803f105407b401b8e8e44e479d8f3908ee3ccc23c8f370e8e33bc67994ad003639a402a924701f6198422f826d0af600e40ea401ba95a3c8479d8f3908ee3ccc23c8f370e8e33bc679801f10de21d400d837504da455473b8acd0992130471693b318ce4be44bd401f8d42010c6778cf3044637fc1598f3f0d723e6439b845d0e6a002c314866303a9006e6778cf31056454400d8f0d003e047c8c08f3d0506132c36494570d1e115c38c854500161bac15c401babee364c8aa8e2d0506129c00d8756823f46c40678e2c81f73c8492386610d7a21046d780411da20dcc4bd818f237501b67868f2104da047c799824502a609b47868f21023e3ccc344824508ce11bc79b80cd01f639a426584f505c601b479f41538d5a0114786801f19e233b40348821103e454439c82231a460acc20081531cd2033479b84e71e7e4aac79e867d03fe080491382e910f622020a9c4f509d23cfc79b92ab091203ea08fc46b023e06e46f8411f848a11ac34186ad008a007c6788ced023e1ce48e182231a4647ac200861700d20c1c4108271223a454421a82010a2634341ee82e91155047e235881f0f6103ee7868f3d0cfa4e94716957f2362218407d8f410d121b6491d86b11e7e0104373873f2be503ee9d28e2d23622194491867d1e720bf48678549094e1abcab58f3f0f6657aa07ac5ff23dd036630e90b30495028e0f1861907fe1ea40cc85f70fe6065a03ec5fb15e9019e08d805380a6019c03e93fb1bae1fe4285850d0b4a03145348bb1184a028c0fa8721180e2fbc60c85f5023d028e5678c0712522e3a03ec06700a6309414183f500fa18945348bb1159e30dc0f181530a16301c9f2852d18321fbc701407da126381c94e807d0292028a033cc2500ce036461c85fd1b3a381c8498cb901f503660338e072126014c1eb81ad028a03640cc80f5177230f45ca8bdf184209c41bd82e91cc205da07ac05300ce424c06c814501ea02343fe8ccd020e2f145ee93e5179d03d63139093289a2edc5cd8ba913e6350c5d2895d1d8a205c7668b9e81b30f5c5388a3b14de290c3f982ae80cf014c0338a69035e2b3c5d88c3901b2142c1ce40d983c61cf43d4861b07fa06642fe80d90fde194c32a8bd90b9e16942d4840d18322fbc07a85130be254743638d7508aa211c4258c070eaa42ec47689b111ce1f2c3e3927f039a15b427884e308520ed4386812d0ef63db43a991e506ed03660e781e30e7a1ea41fe819905062f6406c8c190be2547442390bb12ae26c493f84f127d9036616a85fd0b4a2eb406a86550b9e1744142893b01b20b8410a823304de2c3a0e7c1e307fa541460341af959e014c5348c3903c6134c5c7406780a629a40d7808d0ffa2b3c0f181cf0b4a019c60f951d21e223f2033c1e300cd073e0f18f7a835f06640d68aa5289a2edc5dc83fd0c36078c2fb8197939a42ec4ab927f2a1635349f6856709e2229a0a2c7fd1add028e95b84170f5a068c0514053984a014c08dc0091861028e10280a280a72ec408d805314d2051461b8c391912381c3139093175a2a345ec8c190fde34f20bbc88b07cd051661b8c39028a0b7c5aa4153975a0ab460c414582a6142c2868acf171e301c5f781e30289054e5678b8f03c618945d681530fde195462b85a9055a2ff40a28be882a7078c3128bad00cd051630d91a10936115427f80b9228104c62398bee825717ec38a411b801230c45d8805302362d5208fc0f50861046e3e887fd186e0234534811b159e078ca988c190b4a3dea08dc7d121260b7c3ce8bd9171e1cdc82890a680a7014c5aa40fd83c624b2029cbb1001230c402980fd0b4a375c61c40fd987200241f88c3111ba0fc42fe87f9223e1f2c384941f02564b1457d405381fa046c0048c310b4a453c5678a69180e078c24d86cb0fb21ca402982e68237309430c83ff18322b3c53481e32a3a211c85d81cf05be0d3a082cabf03c6295a07ec009186217f465c909305be367461280fb88be037e3e887370f3a2fbc5ec8b8f20a23b9206cc43725ea1ef42aa40c5801230c470387f9151902ee3f087950e9d02d605a907708ea411205ac479206d0286638846d0f6a09a204dc3d5020902662f781f0811b30dc039c7f3187100ae124802a80a71fbc3c44029816222b2004c11f001207cc19d4009823e00a45d8811f00a6184c00485eb0c72240c4248fc3067500f68cf93128013047c004862f00e600f40a98803138501ce08f800900e5014e02985eb023e02ec0d7405380a607aa039c97500a702340f48053043e0afc04c80730bd22eca04cc2bd00a6) (ReplayFast.packedGroup 6 0x4aa40338dc306021c0c06786470c82210442194932272117c33486670022004c25285210bc2345c6af8ce31c3a37dca388251096108ee28580a7199a03445f98270828b3ee423a846f205d03d608d862518ae0b7c54682e30b521b842cf92a9009e03d408b814503a32fbc0a18fec830f078c5674145862e11241d9902a822f210c8ea8afa809f013c2d2811a809f046c2fc804f229e4fda027c04f022e0444033804f028a061c08b811b0bf20b8c16f91b314ee188c28b924f0b2614343f786bd073201bc6e6878f06a60d641d487370ffa0a342ef8da0828b013c08b811b0bf2044408a82e305be064c03391b30a2e055c0ac850d04761b847c9810b9f2e2c3a071c3fd03a1013e071804f02160b8c16f8145054a025414a8195032243945c0811b0ef2173c2e985d50c4a156420c83d106260e620a2c04f02160b7c08d833b0a1a1de40ca8191236603442ea834b09c209dc5f683571b4248aa085c2df001a002c04f811b0bf2143411e404f85c60b7c071804f0016027c08d81950322051408587ab07e2375c3708737075e00ec22383c7079208ec1cc8cdf0f3a542422f891b0d863c921e4c35b02b20d7c22f86c300790f1e1f8870915dd00f601e866c875f55c490582930732155c1a883571fb908f68ff8b0c828b142c11e410b832a038c02782e3028a55c4085414585c6038c027800b023606540c8814517de027c6db83af19520e4403343af8dc229dc311851702b21fbc1cc806f07d20ea415890f9256211846e984711b4d05168ff8c890289042e905810b0aae1d24aac43ad82b20e621d4c3cb172d038e2fc811a809f046c02785cf0c4a15642ab8693089a142c0538d4510be1952027d383009e0b8c5d686510dc21fbc06793830322175c2ed851725f2038c1f483a881c706440718bad019e03342eb8fa3002e05540ca82e307310ea603781952ae20ea415895730a7e0dfa1d4d1fb06ff40b45f7408ba6c2112c866808a85332aec0f18a5084f317249464275a10e4274098905484e317ec62b93670ba24d9212dc5c924c906167f993f28097012c9f0416785f6301a0a1cacf026f078c53441198bf218943d68f9908c23f5c333879104b64b7c0b3814281eb18941df827504f2409407b40f387b2078c1fe86f1039a0de442a8d710329026628685a9069d01ce61b811b0f4e29a44f085ff255201fc5aa8bb100e6026469781110b4a501c603922b010a17cc38084fd1a0a126c28890e707c902665d892a916aa17fc2b08c190ee6144c3ac80f3245616a45f78099180e02943a5818d08aa0344634900e80e729a49548b550bfe0de41bd8bd903fe306428985ef0eb203cc91585a917de02646038cf9014a1d2c65f83b301a2039c5c780b1129e14cc13887ef083601cca5288e281e7144c286850b17de0264603407fa8022782014c11b005201fc5ec8383194205cc2b0816b14d22b3cae081e710ae196442280f501ce061203fc02914d217fc9548acf16aa186c09a95c103ce215c85d8817115e01fc61b80f30c4a04643f78d3f0ca61dec2868573023b11545f74119ab8221544a5888527b22ec42198c0681e730dc2df8c3880ff570485d88af03ce0ff49fe83f3180e1e8c61c807f183204742168bb080ff1ea43bf402f976203cc52b4029823600bc014840f18de29a2014c11b005e00a45ec8a69026e0e0c2b0817306fe381c95485610f3a2e3c60c8c3916aa37743d4878517620e6c6c084de805f046c01481730ac229a460c83111bba2f640178bb1187202346e7402fa53a379c5df92b7017a105c3d686270bfe1d2c33c4029823600a429181a302e6158470386270532103c6b6919d02b600bc3d6878d0a420dfc53485ff02320c342f08bb100fe45943f78943186d0dfe479837e805f103c536802f18de2ec4046894318750a660148bd90582189c7038c3914d22e3c20b85ff25522be4a5f8b55186e070413885ef05322ec2014c7d10c3229a408d8e0700522f6488787dc8053046c7038b8f25522d543e8840f18de46740468028873b17f464c43078bfa325a147c28f08e211ac826428fa0d611dc818414991862a3207fc0ff256e02f43af8cb91c0e189c546830702120e742ff864900ce2a1414740ffa56e02f494e81491c0e0d2c84993c3018a1d7c20b87ad1972189c0d1850b199a01f43048c43175a03fc0c48067075a136445f83a924360b921d6cfbb075a0fa4106873307a10eb6172922328c50ea645f8445131a09b21ced29d256e02f4703834b0ebe25948498627151a0cf40848649205a0b8c01b8dc306f9042694e8149256e105c3d681a3073a042496f439d8346109c9f19204872f167c1a643078c4e0c1a1c0d29d0ff2375c68d858306ff4adc20b87ad1c0e189c0d185fd19224fec3fc8dd72352142c97385b100fe1ba429e434f8caa2324327434da832243c2e380cd23fd0d2665c86270bfe0d140868c6b18f50cf617186e08677189c3bc432787b207b4a75431d8bfa16c48ff430d881e467431381db2842381c285807d02a616c2183cc89175908a6176822926f10bfe30f82fe837b04cc0f381bd069222bc2de956e85e332d41a642d780ca4c52162c66129ed0afe5ac89a318150af64db8ab88573285c7828a4e856b327464f817519850abe4d98ca9270d0ab618c93bf1a290a760bc8efa850b01040c19026844b))))) (q (q (q (ReplayFast.packedGroup 6 0x189c0d185f90a9214ec32987fd07e20cc208fc04f25520f2403e80c100720094001862703460b8c16f87ad27f64a740b1811f0b4617e42a4853b0dc2259455b85e107121294333823f1f2e077a08fd29d02c6105c3d68627034608e418e844929720f142ce847d0712379c3c691dd023e17843248d3f198a042a08fc4a50cce08fc7cb83cd023d0c763d686270346199433191dd094a157c9734239882e0874228954d012b4ba43dd407d8c4e01341a7816f17924a7201cc095017a0342012c003009e029c03e80d1017a00943888441087211141d7954d0b61009605382e301a202f42fd804f007200941f3839e804b013c954807d00724a740b193fb014e0b8c66692db00060f2416f831d25da1f7c16c8f970049058e2a58bc8804b0a0c1e283890ee2058c75a8e251d623ae475d8ea90cee009423c823918fd0f161f4832d0666152492f431d80724a7420b85fb0f5a029c171862700fa03440608ccd25b6000c1e492a9009e0b7c96f870b218e4624662874d1f2e313466784c324360e240efc11f02c72bac0778a08823f3ad47578e051d5100e616f8737014e0b8c313807d199a000c1e492a9009e0f943fe83f121ea1c4c1588549078a2f2401c831d03be21040b1839f023e0f3c1e68eb11d5e139c75b4039a552000c3138ccd07ca013c03e87fd21ea1524053871307e20ac41e282e301a202f496d83c905be167421d821d12a20f8413b40038c4e068c17182df00060a841518293053e1a5c01c920b0cae102c93391ff0ca6254496d80d1017a03046359387082e074c39b851b089e4f2c23e870b0ffa1e743619592881746cc02d844e880f0e7c10c83a0880b03446df8f96880321040a243e7843a110c18641df8a16029c171862700fa034466683e503a64b6c02782df0ffa43d42a485b102c6077c1f043e5814e4a740ed87fd0e260eba1f0c04f05c60e7c7cb43df88224b8216cc2d901a10f7628585fb229e48aa1e4c04f13c10ebe1d9906e875b1984905854b12f651544518f97033a1d1c57b4385833a006c57b41e9824a07a21bec3a113c20df41c485a30b3a04942288bf512f50df61d089e127561124226838912f6165c5fa4145828a11e47dc40a1833a02840d642039ea2080c78d43599dae05d474f434d9db205d4750433d83ce2b3a194d4b7254d0c6e1f482fd28ae4eac8aa935086274dd47f6430185420a8c5d742dd83da29a2146d005202612d472641b9837245520ccc79d033109de3ce813b073e46b408f83cd03333aec74c81ed042104ee1c5838315e1047e1cf832c81e707544f040df97f22f043c28c0081b3354418d81751da903165ff8d7d14b5026625e83db083e22c44248a6903da4382027c0c50236013c17182df01b236742fe850d0caa047c65c86272126026409d862d0929036608d92a914d20314027850d0caa1fbc16f84bd01b21714915914f01e6301a06cca6907b2143432a87ef0c9e061c2f18423115e22c485d884901fe2b3a027c04f01b20b7c062811b0332370c13b82e301be32e422f824b8dc20dfa06fc28d009e0b7c062811b0332037c125428d82364aa4534419980fa066213bc0d901be046c95480c505be29a45b986232706092e60384bd01e72b3c1ec81e3084622c44248d7d01ce06540c8837915c9036606f811b2552031402782e305be019c5d8834d07aa12f406c810516062afc5c183852909036617182df009e031408d92a901be019c1a682771a62114c3119383180e2ec414684bd067a03649f980b50bfa112c8c89099032a05641bc824b0e762c444978ad081b317b425e8bb107aa13f40798379083e1cec45788b111ae212406c89f51456187c05c832881b354740f18a7f15322b4406c8dd715a503ce0ca819301b604a401a812d1f2e29fc503861f01e509de033862327061b845d8828d205a112c8c89099075a0652125ca6b14562f64aa88a5681bf046c95480c5009e0b8c16f87ef0476037c0338bb10c460d348d585c70bfa092c0ac815704ee1b84146902d23220df2146cbe715ee2acc4978a4684ef1fbc8c48f99194a0232125c1910b261644aaf8fb481bf031408d87ef0caa033406782df009e08ec6e1824b01be189c16e85a1080d037e02782df02361fbc11d8dc30496031432a80cd019e4aa417186e101be023413b86251f3a19442e48fa301522fbc97c902c81bf1fbc2fe91ab01be29a213bc7ef011a050c3128b0f246e35041c8806a847b1a4c2b241998a16029c6a2926b01a22fcc9b040ff87fa56840d8808501ce2a1c06840f5962e377c583873d15e1022e1f880a7074e03445f9808a818b046c954804f05c60b7c0628a690b52167c03380df97de0f6425e86e1159e2c3c61281e301be0de41c8841d2a4a2f6206fd4ad246e34c445f8fec818b03d408d85a90b3e0b7c8498cb9018a117c61c80df184903d608d92a914d20f640cc82df0b5208f407a87fd01fe12f43f7864d05c61b842cf804f159e078c21188b1103a21244a58b0f04ee3fb460c8c25186e0a342f885130c361e9c6839487180e12bc2e1428d814e31a40684277823616a411e80f50ffa03fc954859f00ce190c32682e30dc2013c16f8dc3014e034413b82d90eb509de2d488bf07d23e5c5f99361219a4a8437d40f581ea08f608d85a917dd03d616f804f023616a411d80f5011a01bc17186e10b3e) (ReplayFast.packedGroup 6 0x9402792a9024a0fa465791e701ba0cbc1bc800305be193c2fe80e70caa1fbc1e48099035a06fc1d188b1109203144548a6e8117009401b800f00ee19543f7800307924aa402782e305be174c2ea86250c46321c0458379016623fc06380a11eee035c11883fd1a4242ec45783a2814302840ce40c7809e05ac4ac8357134d02860bc8ee10492095c7738eff0d1251da045c2df190e188c312802500ee003c00183c9255202840458f7701ae08c409a8ed4814300dc027816b17922564917855301a20fa417682a1065d022e04581e701ad022e80d817b1e0101f62e3933c804b000c0078077079205bc16f82e3009e01f405083dd073e4f2c045802501a22fccae340a18bf201342e781ef245501f61d0816e80ef0f24954804f05c601f403b85a3014204941d08118814301dc2d1807d001e000c1e492a905c6028407a93fb0c4a031c15a897b0d02086409d40c78f5a013c01b8c492b4e479c0638caf09a2037434991252ad60cac05383af0f0103d603b85a3001e000c954804f05be047c07a91e72a1a32bc00a80a7161903d605083e900ee16742d1807d001e000c1e492a905c60b7c4bd80f5262a022c15193cb26ce315c3f7838b01f9047e05083e900ee16742d1807d001e000c1e492a905c6031c4bd937901eb0e2c07a40c787d2013c16f91e72a1a005406e80c7065e0a8406840a187d201dc23e85a3001e000c954804f05c60b7c05080371892479c191950d002a031c06880a7052a0aa422884070aca4ba407987fd011a2b72050c04f05c601dc1cf85a3001e0b7c0508693023e4fec312878d0edd047e17180a10a4a01dc2d182df0006003c027839f011603445f995c70d26122c23e83c925521cdc0908ce70ede0234929811f033a2b72090c0770b460b7c001800f009e0b8c1cf808b01a22fcc05095c70d26195c292848b07924aa43f7885f1a5236fc08f80fd95c6282407e8a80823f07546a040a180ee168c02782e3073e022c1e4807d056a0fa4007802505460a4c9e593670aca101c3fe8c568117029c04f82a12b8e009203bc07d001e000c1e492a9009e0b8c16f8077117e028405385fb0476022c06886e117e6113c866936125d234a4063950d0b621ff47eb839f12f60ccc20283ce80ef01f41e4804f05c617e42a585490a7601dc8aa811f073e00941d0411f956e04661c4897a80ef14ec2a4854b001e46cc2fc807d00060f24954804f05c60b7c053844121ea034408c8653035e01dc046839f0e85046615a87ef0c861ff403785e11f1e12846df8119073e04ec4bd411988221d347f88e2e80fb003c00183c92552013c17182df02c6046403e86e10c9204848d9816b17ea047c2a49155089a00941d083890759048605080a701a22fcc62993611a51046602792a902c60b8c007800307920b7c2d1859d091605ac5fa8119023f029c62a80d082334f2cae38451004a19840f483a128aa3e5a03ec2e3001e000c1e492a9009e0b7c03e823b0143112c9e88c1680fb058c2fc91b30a92194c0d7816b00ef01f415182a700ee1f2c046407d8f8e023403b82a126ce455203bc6e1004a0e841c48147070900961f48904801f000c1e492a9009e0b8c16f80cf0a1614348aa800f0c9a191c17e8641004a01dc2cb86e117ea0c6c8fd844d075e1f1c33092e90fd6515404681e080ef009400786410a160bf4323864d0a1a4554067800307924aa402782e305be1b242248dc3230a094c1d7866125d21faca2a808d014226e2012c00f0c82143428582fd0c8e19348aa80cf00060f24954804f05c60b7c01286c90892112c6e1918504a61984005823f014235040f44025a7560ad48aa853b004a0a9c347837d06660cd4176839e804b0ebc3e38025011a03dca9c87ea804b01bc3a183a91aca0e82007c50b0a1a4554067800307924aa4027800f01b200dc8c888c70a8211342fc86610cc600943f7864500de0ea415883b907d217840908015094900962fc8e0d0ca21894046833d1ef5003e285850d22aa033c00183c92552013c17182df001e47ec225844d0cc2198c344869328aa009470680a1007335045874025889a1a4c974844b0bf247ec8aa87ef0c8a01bc0128039217e05aa01cc16f0bf20ebc1af87ed074256cc3fe40258a8248bc1d48d64801f002c01b8bf524b205bc1af800f1b860e82007d0bf14ee316c08c83a10ffa217ca844003809e068c3138003019e0334285850d233a07640ee9155077e0ebc207831723f617e40068de70b2e145c53b829b2561000e00780250006189c0d1804f05c600e41cf83a1043a103c1f482ed006e4f7419a84a50d2601dc3d693fb07be438c29f956a80ef009401c81a3009e0b8c007839f081e0e841f482ed27ba129431381db0006087401b833528420f2495482df0e6e0d3c0ef8369239a233c23e86490bfa023416e8adc801f0094001862707924aa402782e305be00e400782a5013e03245dd807d00ee46740ec81df27c20ef4a1493d109163e5c13b400f80720094001862707924aa402782e301a201f408f81df001e19242fe808d05d60ebc0ed8163243608e2175cc8b22b60bac01b8239871226e40bf8ebc801f077c31381a30ca61ff43d583c7094a178411c82970d1e55f40e384510b3a0bac00780370a420e243a8897b03a6368211cc3f10f56189c0d183af0aca076c41988ce83bf)) (q (ReplayFast.packedGroup 6 0x512007c00f000a002400183c9004e2fbc19e8965051d009e00780050012000c1e492a90a1a0754012d29d25be4624248400f800a002431292a9009e0b8c00794b9082e03ca007c68b000a002400183c92552013c171800f0306401c079839f2a0e4a72007c2e30dc21434002800307920b7c141800f00c2143423380251fd2010c4c3400f8012189417186e10ef200141e492a9009e0b7c07992b7253a4b7ca1f92d10131001600486250792013c1718005001e02b40138f7f01161a2c0228f1a81173424a5c83bf080e0e2c79f402789fa013c17182df25d2472c681806905b2350401394ac801f002400284fd0c4a1eb400182e305be0a0c362800f08e619d404580a715ee1de42488d311e5a010c6408a01094e0c0478d40a79a1213f417182df04aa011412c8f1b1e7e0a84149829f06aa2542045c47305c6022c57b84fd0d8a0b7c97493fb014e3c4c603891909660a8412b8f18814f0b8c05382d90006013c171934523820a5c1518407048d022e04580ad85c62c3a047c491092e1ae42ce92d6811713f416f86c50006013c171806905b252542488d41295a50ec0134069809e0b8c14a82a1246e219c203400f8012000c0078f50804f0a4c203400f8f5a000c17182df001e2c3a002c0090c4a1eb400182e305be001467a8f511e924ba428689811e9a003c57b8fed1e96394c8ea85750c8e50c4293400f99ea095c12c82511e1e3ccc0598f22800b002400182e305be022c974800f27f6009c233800523963da2013c2df25d20b8c01389811ed1009e23b800585be4ba41718283015a38cc16c80271e4e02e443c88c1118a20b4414808f000a094403440b9894e3c4c17d40ad85060a8406480611cd6095c3c9400f85be022c974800907924aa402782e3019e0334285850d1912003c23b8be50116142c286800919121eb416f92e905c6013c95483c9019e0334007847715ee095c12c8251015a38a46238e2b1c5a02ce149829f06aa4ce2056c50d095a2ad41738b78801f260471b8e6f001e42240568f72801f260401f8283001e12e47be82a318821e2c6a08a00815b47547cc88410b2e54341ac408b80120b8c16f8f6d019e0334285850d191238ec738808b08ee1b847bf408b807e0a0c00784b91f0a0a8c78d8a010492095c79686311efd003e5ba80b91561002600180090ba2022c0078c06808b08cc12b8f7e801f0f240048627008a003c16f8737015a3db425984b51f0a0aa471d40ad87920024313804505be1cdc3208f768143079c0f689ee8117142c095400f8012189c16f873700064aa402780f31ea1002616f873700060f24954804f05c600240078183200e028481e80cd0a1a2fbc045904926ea453414740a1801e002416f873700060f24954804f05c60a0c0bf81791d7e3bcc824949f01b63f8c0508bef0ef233dc09281231f660be400c824910c61ec2050c46708de21048184045a5520752007c00905be1cdc00183c9009e0b8c141800f09fa028423a8bef0ef20d3c2ce83a1073e05fc0bc8339008a124469880ad0c921ff41ae83a701663a547748f03063e19d435081c91dc502ce17683e906ae05a41e8829705ee087a056c6530bfa02347678f0721363ff467b86750d4207247e84045809e0b8c16f87370012003c05092a9079211d45f784fd069e0e7c1d082ed02f205fc2ce8779090a02cc57686530b9a17f40468ecf1e0e41d405693d5293e01149478fd11ffa089473240b3809e0b8c1cf83a105da002416f873700060f2495486490ffa0d741d38687254e098c36d8669015a3fc48ee83a91b421d740d28cbb17ea048a056c40f03a9028623a83c916d213f400192a9009e0b8c16f8bef0ef20264698805722f2124204ccb6902fe060c75b8fdb01b6048c092809f041a393c7d68021896a1f22007c00905be1cdc00183c905c60284010800f16d2119c04c40a185be0b8c1e480030e6e0024012828301420a747f4817f1d8e41ec056846708d6210482e40ad80862fbc2d18cf7130e0182050c00905be1cdc00183c92552013c17180cd0a1a022c5f780998dc20a3c8a684772119022e0ec8077833a00b60318bee804b34c401284670dc20a3a012c025293e003c14e4025801e00860c19014801f14345f7400985be1cdc00182e305063d446848009001e3cfc0168f6d019a14347bb8e71108200fc7af846b00423cb49f0805706c20d9c8bc82cb246e0092016cf3f1a120b8c16f828308ea00847968d3127c2015c1b0836722f23d7c1659237008a00965008f1a804300841418043049a01a450088211e36447415082a31c7602b47c2400f85be1cdc171804f000600240078f6d1a1634247a883a1073e20d41a883571e5a36e494780431e36089471d400f8e6e14347bb914d06262fba004c2df0e6e0f2476c817d1e7e0b7c39b83c9009e0b8c0048f770c9a191c1a68f91074202341f4827c80130b7c39b8ed9069e00243298f910bfa0232004c2df0e6e3db40018f51009e0b8c1418649073e1ff41d083f1074e0be400791b300b61b847bf84730012159415482a31c763c6c10191111bf500267b684730642071c78d8f85005a0022007c2f91ea20a0c00783210ed6071c78d82030b623e14434846722a6538a007c3f11a1634241418f8d0aca19fc14b82a3243e0d5478d80410d563cb2001c07701164e0c007804d2796) (q (ReplayFast.packedGroup 6 0x30640f6836f05da54243838acf2a163534096877b1afe00f210fc003018e10345aa821f042606bc61c421395a229ac1fe8212843f000c5aa83ff018e2b3c534821383c654120dacdc503da4da20a4d437036903f69fd850d02922b3c31280fd0ff2315c0018c0716aa29a41098b8f082a06bc1858bb08433167c02942138c4a4fec28681490ff2315c0018acf180e24a45aa41498ff205241c040fd80061fe43d2894901f9083e38d877300c601ac84841ef83de3dca098cf4b02623d9a0f7cf5903de3d2a106cd7316a103be2e480ee840f26bc34d42039ffe3c241a390a88003119c00041f989fe2fba0f8c47517dd017e02f8bee83df11a45f741e188f22fba0b6c1a102d906162cf818483bf0e4416b41d98e5230ea0e4c06d272106ee1f581ba838b0e4411441c382020d2202ac60303e101260248054819701b406541bf80da564a0dec3070235065e3148196835f269408d41a580da56ca0afc24502bd02ce93b85172201027e00182e48117022c61b83db03ce0e0c20184cc8117079c0e2809f034a30e43c1885b12c206bc3f7808b016641420d7c1e70f06215c40b88f9183214540598c24834b027c1f681e70706046c46e8133971e000c3cc8b54813f079c5d883d50266027c61c81a5037a2e3a0d2c11b003e1dec17f409f9762079c1c1897d013e3092099c11b0fde1fe40d740b38236188c0f3838307da17f409981a5016630649db8651060e447c63c859d17de21dc534935b099e3ccc2158c068167046c3f787f9016630e20d2c11b0ed6377453b839d14d21fbc61c83d91241027e099833902e6071408d82f9070e0e6c1ea81e70cb2496404f81a514d229dc6fa87ef035f248461c41a582e628948d6802f1d310666a3c832d262a56c40b8417da23e118c3e3417b8a1a01f4240923f021a11445b2416f8de617820b6c3eb064a070a0b5c66b0dd6084a0b4c45f25f2064ca864167832a05bc4f0416597de163c882902c82c72fbc36c845d2059054e2ed85d70b16161c1bb4021804202d605a849717dd05165f786e1016904fe60c80f114d104ee1c58b0e826b0e1c5d8412b896e5172091d1fb047a113200dc495003504860f6809e823f0a3472384b31c910466248814517dd04262158bee81fb1fe49ed8d5b0d1a20e420885fd0c4a1c6422b93b1040e1f942bb94fc81eb4adc05e86270cb61d7c2ff887d0c120422079c45f0022004c6c240ef8ba2194206ec62300fa024200dc01b17dd031e703811a818b04a40c840c1827e3bd205ccbb1186e1d6460c40b38c420eaa056d29d00a24ada053c62b018251ea04fc173035203bc78e4099987241445ec406b80d62c52047c6652c2d022e61c8d4d159d01b62fe811a80d72c143ac8aea80d32ec40fc8b5480c7301c56f8701162100163d580048097012c48a40558d4e247a027c17f02f23a5a025cc4b006e42fa017cbb101de00ba022c4492afa2252021c06d1e6900ee0f68054804f407480884b71c95008636d86b30dc1006e82b8479055500163d6808d00dd000e08d82e30036001400182df255200841e44025897a0f6420e88af116242ec4248dc5157e46845c140218dc218943bc8009959e29a460c8b8f106e37a2002c2e300361b84004800305be4aa41e4800501ae233458782310716008200dc2df000a006c8874021924a0f64534401b800a1c8417192a907920b740048625161e013c17182df003601a44a880d1082249443f6400985be0b8c02792a90792001416e87210a1a1b840048b0f0c4a006c0108fbd246d0086312801b0f5a0a4c14f8021101a009420883630fd90096312838b00d6193479c40218742527c203831f0569006e6a094ad05460a4c1d0839f080e083ca3583de801305940318b0e80070b7c171804f25520f2400282dd000603342868c89233a0594370840f073e04ec00d40038c4e0b7c171804f25520f2400182dd001207640ed80c9081e00ec1cf895102760a8c7168f331e6e3c840108f0c80130b8c02792a907920b740048059004a0e841cf83e902b64dec01d82970085009601282df000a189c1a780090b0208c4171804f25520f2400182dd23120104420877908ce016494f8d31295a01140ad840f26f6009c151803a808b1a8c0968235027631341ec8f331e760664a7591128013189c012834f05be00141718003001205943708400801300240018491004a2334313877905be068c171804f25520f2416e804503ba467406883bd077e0f0c207809f0542012c1cf86dd04ed01163138025119a1de416f82e3009e4aa41e482dd019201440e9943f00760a5c15182a7004e0e841cf8043a4ce0d74576403b80064d140b340278dba009c1c483cd2a65009e1f4947922de05b2004c627004a0d3c0d1800500064aa402782e305be160c3ce815b081e0e941af8365233a4dec1658c6b007600243bc849106520492004c00902c9009631381a305be0b8c02792a90792000c00282dd0e424adc20b929d25be01446629189004a1b840a28af71a823a441498db50741009694e92df23124adc05e9165082e189c3bc8025091e52e42ce864926b2054c18e400f97de00263708144800b000c1e492a905c60b7c0048005001e4ba48e580270a1a023c95b81d4804f002400283c9004e322419e4027a5520f240028bef05c6002400782df25d2472c00181d512ca) (ReplayFast.packedGroup 6 0x398a026c04300ee000c60380ad014e278402683a508be07b402d8089169e07e411e404d814e278403b804d253a02643ce81ed0081013605389e100ee379c070804d176204d409040e1814e24d46f380ad000a031c04f80430236189c13580d118d2074c00d81190b6211342fc8131199d013605389351bce02b400280430236189c07085f9009a194c0688c6903a621ac66795b50a921dac3b68119131a1ff2070c0a713c201dc0d485b10a51029e05680c7013e010c03b811b0c4e32e45d680d1014e02f41ca8a852b3a08241a5818e815b031c04f804300ee06a408d8627000603245dd95c924b60774860834f081e31340dd8bad03164f44053819904ce4be408c40a78352019a02dce3118ba38ca021c1490236189c9c18c570fde142c2fd8077018e000c07a8043015a016c053859f2366278407092b7082e4a745dd93fb227602c409685830fda1c849748cc7131a136445f826d06f20f8c06381ed0582108c19388af0f8a2e0a070c11b0c4e4e0c056859f13c2315c3f7850b2366010c03b814907c6031cae881ed084622c44248dc51706387c60e40ad8086046c28580c701c202b49fd879d0132047c4f08cb908be309439b910f023a41ca08fc0430236142c05693fb0f3a026402081ed00ed02b6070804301ea01dc0a4811b0c4e4e0c62b87ef0a16031c00187fd015a105c94e8bbb04a644ec05084d913fe047c2d289e1027e09940f682c1046630dc612811d03b20a2c788413f81ea046c313938301c2315c3fe929d008602b406384172276142c00180a1177613644ff811f0b4a278403b81ed01ea046c313938301c2315c3fe929d008602b406384172276142c00180a1177613644ff811f0b4a278495b80b104a601dc0a483e30fde031c1608423115e21fc5c78bd9244e0e0c3908d0e823f16c445f818b04d90386021807702920f8c08d862718ae1fbc2fd833b1b3a27840f682c1084622c44248dc51831028676d82c50f3e2a4a021c0f5048a046c313938318ae142c2fd84a700ee06a40d180032842103c84980a1233a27847dd80c9017a087400c8043067610ec1868c1922461ff409f85dd093e1c343e1926701c21ebc0928135042a1b543368ead13be3ac434c86fe808727848ce84090b62110c8918119093e099c8c1826b11ea2d2409a81ed008503d6063809e8143067407a40778236189c0d1811f014217ec2858c5727061fbc0378a6903721d2c21980a527fa21045de8cfd00ee57ec24f86a481eb189c9c1840f074a424c0ed85b102b60812050c11f01ea29a40dc811b03be472441d85ff00061ff40e0942b07e6442c9fc80930386036ca1494e70141067e0cf8b068383508484983110b6106ee49a8de7015d047e07a80c7013e046c19d850d0c4e0d3c46685a914d227842ff883b03721ff49fe8c6f144a229420781c101321e740eb826b0e6e0a14014823081eb046c31380c7000632249fd81cf067603d44f0811f00b635840bb859d0bfe1fbc15c8a2b14d60fec0e2411f93c2031c04f811b256e02f464493fb17764a74056800304a629a42ff91c9037643645de8135189a0464186826b0e36047c60341cf839e03d608d80f514d1073e5dd929d1912046c5348965256e02f420b80ad0f5a189c8e481bb186643645de85b10232160c2bc87d70fda1bbcaf7412ba56e02f43af8c610b52014c08993ba823f0a34095811e80ef06e43a5843300ed06e608d925b1ada032449841ad864606920cec627081e46740ed815b0b95038608d86270346103c1d2919d01c2076a0c1d01518ba4032098c6630882129206cc037177d02862d8889f0a9a04647fd856480ef2ef408c406da0f2416c4518ef8809f046ca1085fb04ae27842fc8255009e01b403b918508921a5c8c8959d01b20e3c1ad8fc5033901de4f0942101420e3c03b40a193c2028413181090306400a036c04f023617ec2fc806d0372192c0d6813108924f4433080d1248e006a0dcd175011a3dea098c04f023601b432a87ef026206b63fe86e108221e541c7826122dd013e08d806d0c92191c8ba804f035a02340f88f70835b013c08d864922ea191c2fc85fb00da02347aa8f71230a07847c1404f823619248ba8647284217ec12b89e10bf2095403680a1035a073c131810904b227840dc918527565674027838f06b609a40ce426383ce2b0212cc9e1014207e482141cf83da073a12bc11b0b3e05641c8819282633dec32581311ee509562ff811a81cb169c0724253866e38043164251a7c650c2126ce7b06e204e473f91491cf90926820813920c1091e7b483711e9108fe9ac9104847b04747ab423b864a04a211cc1ef006e06520cfc19f15e108d611a8f4d02723d6a11acae706e23d1a119ce3115ce38da114c69d293108960f689e0843f14342d4881083bf046c2ff8627019e033463d41d98bee07b465541c58c9e178c6558183046d05260018b5481e3076460d808907c6489c0788148836b572406841af8c4a4e0a038ce4106e2391201ec21f05c2046c0018c0700e22d5c50c83d9007901c610f8c0702360b8400183d7186e00f6063806514d200f44f0406587da1eac2fd850b05da0e440e2806503be4c9c6c984d709b21ef413c403d881a06bc3d581ed02760e8c0da88af2176255c01e8ad31626307449295090ed630a437b8c4b0c46145c03884d0807b)))) (q (q (ReplayFast.packedGroup 6 0xb84075811b0b3e064c0b380030e3602cc53b86550a1a0472059c9e100260b8407580030e3601d408d859f0326059c07981570c461ff43d680b70bf2434c3bc912f022a145c2f083f50522020405d8c5b0166118407ac26d0cc2086a05bc9e100261ff43d680030e360b84075811b0b3e064c0ab816701ea02dc08ed19100b64d74087d04706e2422a05bc00300261c6c4f082e101d6001c08d859f0326059c079814d0c460914021850d00fa096c148858f021602d413380011042207c8a88739021e0be409480b7001a03ea087c10f18b23e7c4fd8fe0821f40144fd8faa82174f2c23f826c81eb059c906858d00b61434249848f0dae00dc113405ba322016a079c14d02ae046c2cf8623000617fc24081111b5604341a2828923561434066871b089602a41d987fd03fa175c19f87ed0b1a016a075c11b0b3e059c0738193029a055c00180eb0bfe36540888dab2356299c3f78bd901e302e404d40eb8236167c0b380e7032604b4021800301d6178c2fe82bd0572565403483fd0362211c85d8b0a81d7046c2cf816701ce064c0968043000646ac3f7806b1bae57440b380e7025a036456740dd8ad2393a06cd59501b229a40f181b121e208aa06cd5950b6a02f609b884d045501ae0218003057a0ae4aca806907fa108c45788b121762124a9f81cc80b7411c09c9064809b1c6c0208069000d007e02181428027013408d89e10086016c2d485a5015a1b840358235002632a40c7810d0285004e02d811b13c216a43708043009a1694056806b0232191c3268641019e08d404f801301ba007c1648fbf0fd602f200fc00313c2013408d805b0b52169403586e1008602b408c864d01ba1c6c00f879d011a057c06c401f80062784026811b00b616a42d2806b0dc2010c05681190c9a027c00f9359042e042a06ec6e1008602b406e823481c319a4330845702f9004e08d85a90dc2010c2d280ad0232191c3268641019e08d404f801305920b343f580bd01bb05840a140bd8f3a027c16686e100061c6c0f580bd028e0366031819f000d02f604f82c30592010c001824102da050a009c11b0b521b8402185a5015a0464323864d0c820334002809f000601740098b0f1f2e1c9410b808d26b2007a009c011017a115c00983c1079623841a1401382d6004c00884a50b6d02f688f87c707720fb49df883e80d7046c4f0805b0b521b8400285a5009a000c6c4806b0c821934323845f08ba002c33486610cce115c10b817d01e63e5c031807480d7046c4f0805b0b5201346fc804313c2046c026805b0b52169405680bd1b121b8404f811b0006117c63491d508ba00440688661015e085c03f86731f2e21440f5806b04e902f64f0804d00b6046c2d480050b4a000c32186490179031e6fc80bd88be31a422e801101a219a433380af034203ca056c44b232207da050c67d0d0640ea04ac27328960802044cdcb1dfa417c6e48feb005640fa03bc1f118ba40ca02dc9e103260134021816701b605c402b805900b6046c4f08167000617fc03f81b3022201dc370801b1f2e033c885820e80ef046c2ff850d091e01c6452922a80b7046c0c9804302ce036c0b8805700b20144654800304ba034428686e100b652b47cb810f27ce0cac18a81c918a201a603b82bc80b7016c08d844b21a6014a02dc6e10086377c11a404d8236278402180030c46167c04f805b021e013428680cf019a1b840c98157029a01a4006827b040e175c07784a3012202547cb82db07660a240504069829a055c2cf81670dc2043c075801700d244e408540698b3e059c08686e10472059c8c886e1021e377c534807100d22e945fe892f157501c60f18a8e80d302240348070814f1b8c2c4858d02c9013604f811b0b3e188c8d9834f090201f412d87ad082a064c0b3804d029a02dc37094b90d12034424782d30b1a461a02dc9e1023601fc9a0809f0236167c31180430006064c0b3815702262a144d7827b00b6143406786e10d36175c07784a30122025416d867b218a07241958f970143281c4b3947d1c690256168833f216a1afc398405b813e046c2cf81670326055c542827b034e039c311804300060d3c32a80dd082a4fec3f78325049e016a03bc1e30571016e0318a09162a377c24e404d8326059c05a80db20fd010e02180a113c201dc603804d2842031c02d95d100060252050c05b009a046c313859f072e14341a7409583da116202dc11b009a50840218077000632245dd93fb0ebe2784603871b058207b417d80d916aa02246b981811c45013602180770352046c31380c700060134286833b00b6103c849919d13c2032405e821d012a4fec04f871b0f1a07b460382fb2796036421f876f014200bc05c8ea281430e3c19940958086301c03b811b00b6424c4f081ed00060254050830f16a902860638b8e812b02540638b93012a000c5ad83fb012a01dc2fa811b00b6424c4f0840f233a02c4026833b01e1025603b811b00b6424c4f081ed009a143431380c7000617f43298b8f16aa1fbc665405b8236013428680770c4e016c1a780990f3a16a4112804080b7010c60380c7013e046c026833b0a1a01dc0d486270006105c94e8bbb27f604ac05089e11bce07b417d809508a101360268c890236189c06690c1081e02643ce8043180e031c39b80cf00ee000c5aa8089221e) (q (ReplayFast.packedGroup 6 0x12c15e82b900720ff420e88af116242ec424805101ce2c6c0c840519afa301a025c075021e00d4026805102ae1184330885100961122028c6230322164c62291910dc629dc25580bb010204c2026c5170b0e07d201ad08b15ce4192011c11b000a000c38d80cd019e003400989e100861b8401a80230072043c6c9846d1bbd00e6021800300d1008e1cc809f059a0b0c01185c70bb601dc8d540358dc20e6404f80050c46278401a864b0ffa431401c82cd009a008a01cd0c50dc21c6c4f080390bae176c28e869b009a0b1c96392cf1b6a19bc0c88d410152161c0318019211624ac7ae404d8a2e176c2eb87ed0b0a16240fa81ee80730cfc33d82db076e0f2c13d816e806b1b841cc91ab0b8e008c01c86e1063e364c6c382351ef63e640f540238c46446c0488694801b004c08d89e10086000c011800d006a027c026871b00a2364c493800507321b8402c806300d2219c6a082cd058601dc0f58f7a80ef19143fe90c50fda4b3c07c819080b31b84021908b02862b9c7ae405180061c6c01a804307321b84087806300d207bc6c492f91f3a3502026c9e10026008c01a811b0086000c026824b07320fb41d88122809b4be422e819108ae06b41cc400d80060034135801b0083117c63481b4801b010c006804108960512020c11b0bf20132011c01302362784001850d0082014433080590046123a02cc0510cc2046c28680030d12008c00d40518086046c286800d02a2114432b804d823601f41cc805524550036006800b1952064454283988083004c4f08035872a019a015c6610047119496b81b48027046c4f08043000600d4009850d0b5206540c9802301b632a4247801b02e21a24657801100a205ec4d64013806a2784009811b0086000c0158d890046010403f804d2bba03d422e405797b202e404d8bb0809b32a4086818e8047010c0c9816700b2008a020c11b0082015c00180432106045c02640578236169400280030c9a190c32480c68083046c2d28005000617f4020864d0c86031a020c0e108b900ae01a89e100260b8408d80430006015c2d280ad005601dc2fe804101c2025204ccdef0db1025608d85fd000a1694021806707da06f489080cb0ec6433c96286710dda53f408c823515f6033c320841905de0f4404c8211012a078c0c480d7197606ac63240999c3a106c6c140958422078c56380d719b615ac6d9404185c2046c3fc864d0fde019c08d80030086169405681191ff606943aa804101ce063c12e84e101a1010608d85a50086000caca8041053229a40f18ac1021214d404e88e280831e7411580411162084442481b11afa17c406f40778056010c4f0811b006a004c02b85a5015a01dc08c8267047e0254321811903e61ff413380990fda56bc033409982320b8497491bc812b046408d8089011a189407b87e5077a0ecc35790cf065e086203bc00300261c6c015804313c2046c01a80570b4a02b4320864d00ee02540a18f4f02723d7204ac043023602b4170800300ce01a407582348113000c38d804300ba01a47aa81391ec901de00180430f3a013604c804c80bb41c409c90528057046c01a801300ae0b840d085ff00fe00ac06786410c9a442c14483b31356023439b80030e36033405b8e89214213d4838402b823601fc02189e1006a004c02b85a5015a0914001811904ce098411f8ffb00ba4fec0f980a7031201dc03095d30112028485b809503360c147758d6b201640040158fd2814f046c08c93fb03e6000c7fd807700c209245f18bd914ce0c241bd901680bb278408d8057006a004c02185a5015a046411f826100fe01749fc87fd220602347648077817201da02ec9e10236015c0018013008600d42d280ad02323fec11f826100fe062408080a7220602cc064805d068902ce08d80130ffa0b8439b808d00fe00d405990a120e2139c84240b3811a1ff40018bd9057e299c101837b020e29041818c0c814f36ac0ae805c80af00d44f0801305c2046c02180030326059c06d81710022015c32a80fb0fde57240db806f034201fc08888110c4a106405380ed055a0882053c11b1022321c31280030e36016c5ec82bf14ce0dec08382310305015e059811b13c2004c0c980350086059c06d817100ae039c09682e10006036403390d32b3a029c02d912100d203740f7862501d7099c11f80f70fca56bc97692e90edd0376046806a81b302cc06789e10026046c0b3803505c2000c03f811122161e9438d808d016e016a059c11b13c2059c0738193025a00d400187ef0166375c06c806b00fe04445ec80f114cd0366001871b0236033c0b3805b21a6501c02940b393c2004c01a80b2816f1cdcae880cf0086000c15f82bd14ce1ea4597819b17b20dec083814f05d208c45a788af0a9e0a1c72740b385c2046c39b8043083257443f7806f0c961914067819302ce036c0b880570022039c09680030f3a1ff4885806721a656741f680a70f9e050418c80d902de035c55580dd1c1e0d046ab40a788ae3fec0b1869104d900d64f0801305c2046c02180030c46167c0c9816702ae03ac07980b30bfa375c9f991ab0832143405b8035140a1b8c62280a6806b05340ab9191014e163c02d85db08ae071c7fd824304da00d4aab823b015209fc10540b7a2524d74230826d0cc2115c01a9425034a086a059c9e10026) (ReplayFast.packedGroup 6 0x10440f2898c8027008c1c9811b0b4a16a4ace8003019e0334320864d0c8e010401f82610026563401840418236191c3268641019e008c1c985a50b52567400e82e102aa06240a5804104125142020c0050006046c0208031224206f407080cb0dd6233a01fc3932b3a046c00e82e1031e040c01f822f045a2a140d380410062448406586eb0dda020a020cae90f1a34fca50813c807f000c136958d284a06f4018c08d0111008e08d85a9003a0e4c6c48007229a210c1b9400780060102000c00d002e0bb408d807f05f2278400e839321924eec86b90d301ce044c09680310a1a008c32a85fd0fde2f6c035803f283a27841c982450672114423f810b0cde0dac0038001104a0dd4450891d071a08a480e403f891e0a0400d40318236007486b93bb25f20e4c8698003006246441bf8ffb00b500c608d8393003a4eec86990d7025a00fc8c880032b2a039c17682e100861bdc25e8a69030e011406e91210fde00c46bc8422808b04b408d84111bae4ea4035837f0fde40ac4c6403fa322039c17080430006046c2e2860d0c4a05a4276837f1ff6016c06e80130fde00c6aca8a69030e108c45788b1217621240e68d7d1575008e08d90d327761434915941d07da4f2cac0401782362784006801d002e008c01887a500a500c6006811b002e18940118ae91a7e2784701801d07260b8403381a10bfe00d40c7813d02020942011c11b001a2784011801d8b3e0072011c11b002e18944f08067043e046c006801713c2019c0ff85ff0342104431287ad072600c4130898d05ea198c0118035031e0db408083b50a420a242f08093094900d60c48c7721b1008e018811b13c2003403381ff002e1fe40d4800317b60e4c02190c902ce2514011805a8063046c4f0800d00ce07fc73380312192117c1bf403182362784006806703fe399c2ff80170c4a1eb4001864d018e046200bc9e1001a0e4c08d8003002e16a42d2859f0432399c01a803f0c9a1ff408c80311b1209b201fc035023627840068017043216942d48e6702c22f6c046803f008a0dc4829404580062784006811b002e167c10c81610352010c011403f8ee602e484e4035823627840068017043206a42d285a91cce167c1c98043000609847fd80350ffa0234aee802300b9005e1c9811b21922e2400e816700ce17fc6d58c3f021a0a2400b83b72456033404187fd01dd00d601f86b1283e00d201fc6d9219e023c01ac565076a478a009c0e1013100364f08013001a00d401f811b0b3e16940c585a906f2010c0018067072a0fb402485d9008a2b1c5308c0303c60832024c11b11ba027a022c11b0bfa0fb4022800306f2010c07e85d9159e1e74aca804914a22964521821102120302024c1e3083a22bc85d924b166e35cc5e2403f93c2003400980350236167c01c8379000656541fe8a6903c6107445788b12176212401f8d0707de492c5a88d73180500fe0f183fd007e492c6028d7316a500fe59c8d73178d00e60218ace806b2784009800d031a046c2d285a9008601fc86c93f90732033c3b9826b17b600e401a90b72102078484b4035801a278408d85a90b3e004c0c693f900fe0e6486c80cf0b4a399c1358119006a17fc21283d303520de400183fd083e22c44a58c0700e6283a01cc00d13c2046c2cf8013031a4fe40d480430006008e01182bc806b046c3f781170119008e6038073025e2d3a006c11b13c2003403f8023019e4364885940701ce00d43d287ef00ad00d604680568047278408d8013001a01fc1cc811b0bfe193c312865504d602d43fe93c511490036001804300260de408d800d004614344f08d610fde4fcc2f185fd0072301c01a823707f2332201ac21316ad008e08d800d00260de44f080430006008c2fe8dd727e646ac06780cd0fde00d412282e104d6099412f83952ba21cdc01f804d211a035caca841f115e012473781e311b501260288049057621d4025837518ce38da028c19b2b2a3cac6a78058809b27840348fc71d0639745738c6720ce2084026915100a246c48474069aba21fbc4f080d72b2a107c0cd88af15ce01d40348f291a92016203ace7d1cda388473c804d03c6014450c828b1d0101a602482bb10ea012c1ba8c671c6901660f1804b14722f6415b8e6080a31b243de88de807f01441b890491cf6395401f8fde80a339fc72d908d007e3fba025c1e3145500fe02491df18cd00d6006811b13c2008c2fe801307321b8466f83ed008a0dfc01189e1001a046c009839919be17f404f91ab0fde4fcc06680cf1bae0de40218003223600d40c88f9d0646069437b86e1019e000c01f8e351a8251f4504403f89fa010c00195950bb2107c45888d1180e041408485ed097500d688d89e10732337c1f6804505661b840ab84610d32115c0d2810f0642050c71a8d41049a319c01f8821103e454439c91b104463c2a011c11b001a188c009837913c2010c001802323664fcc32a85e30fde00e438d834f009609ac1ca8035016a55e43b9919127a20644068812d231a02c406987ed07ee424485b841f046e22bc53790bb03c6072a025c11b0c460d3c8d9809f0dc2051401a81972322361c2304039823619543f793f30bc60de40218003057a0ae401c9595074622bc45890bb109203fa011c11b001a004c1bc89e10086000c38d8005004609ac1ca83f52af2))) (q (ReplayFast.packedGroup 6 0xe6c6368fd70232034c9d9807b01a10066000817329a200741d0400b83c2002a00bcc07002600540008043002e075408d801904d616740fc824680331ecc000817302360e7c1d091210fde00f404f40178026301c00f804300060bec042801705c2565425e841d116221244728a68802f301c0098015003e0bec042811b0b3a188c000817300060e7c1d0804f0ca61fbc1d188b11092252c4728a1927b200b45054013980e046c2ce8597089255f400b88bf27560be473386610cde112c00c93d1230a0004001802300260184016805f02ea08044309151122e00ac0fd8e59004e41f2015c06d004e389c2c08e56804f0a2c50c808701d2201a009c11b0b3a078408d859d00260002011c11b0b3a007c00dc01b1d35005e08d859d0b2e399c9d591850002010c0ea802f002e006e0f08e9e802f00bc9d58e9a802b046c2cb859d000200548c293ab2afa4f44603802703c233745738016802b006c08d859d002a3cda00dc11b0b3a0004011801a80530754885871a804707e4603402183ce29fa00ec2450021006e800817902723bac00bc581201500560f88f328027004c7b4835918ba16047ad401382fe05e47618e9318ba1604760400b8232160400981790015004e77b81f11de1003e5818a07001e29fa008c047007200040f3800d0265003e1fe803a801b000400682e1027500360008043067a010c567800d00020e0c003800317b230945aa8b8f22ea134c61c400d80860004001833d159e1fbc5aa8973171d002e7a681f1048d001e0218acf0002000c08d808b16aa2f640f380292b820f5c42a90bb124a2124457813b026a3714ac182e118321fbc5c788f9011a18947b08ae88003010c001811b000217ec285800713c21694005862527f6194c3f7800d159e2d5460c8c3703360ff4039861b07ae144c3d385ef03c6273445395831956126445886f710924ee426d400d8236000428589e10bf64fcc612400b8236278400085fb0a164fcc61289e1023600042fd850b27e6002c0338043000600341708a6918722b3c5aa81e301461cf461b806517b100360058043000629a461c8b8f159e2dc45aa400b8236001c4f085a50b5200049fe87fd0a1602ac0528270800f278408d8001000e01fc00582e10236142c9c1800d035e195401c87ef0c1a17ec0218003245601940d28b8d025a0ff4007400b8236142c9c1800b012e06bc32a80390fde18340218003013e0ff49dd8395150a064c8648010801b002c08d81af0a16195403e800d00721fbc9c1860d0bf6010c001930f016a57e49118685245600841f68395065e0ff40c982ed002304b4007d5950179002e08d850b00724e0c30680d1001602c404f8395032604b407190bb115e046c28586550fde000caca81372b05003602a87fc8017046c2858d4501a23eec9c185d50ba617ec9f9804305aa030c1678a8503220abc1f6922a800f046c00085fb0a164fcc033811b0a1619540d793fd0ff900060218003023627840068001002e001c0078013002a1434066809f00ce05640c88011001600dc1bf913908c23e643cb90fa802305640c88887081a006c1bf9139002204a4aaf82f316da1182008c37f227205640c980050c4617e453b8517189649e46e6879706a61ff423087bf002205bc4118ddf19fd006e0ac840d089a46443318a772bd2373464791390ffa0b6c1db8122802b004c007811b0006007405a8033015e005400d81592366031200dc01d001e000c00980b5006602bc03c801b2b92032404f840d257e154416d401d813e0344009800f0236000c16980b5003600740188191213246442288023005500c6007815900cd007606180bf0236000c8d980d5225e249c07289ae8027003c009801d00065724064811b0caa027c20686e1006250740ac88cd00461f7c0c240318dc211fc34480331faa4a949bf80ae803b046c009809f0dc20344169801d00473f5c466401d801e019a009c5430235003e08d85ff001e004c885811b0a8648aa009c11b0bfe033c0648c771022064431283452606027c178922a801f046c2ff81ff001e143403880b4801f046c2ff81a11cce02d41bf80cf019a44e4144809f076a0ecc1db83bb05b63e648ea80110c46054c8c74007802e0004006811b13c2000c2d4859f000e033c3268647013e1b8400e800f006a06cc885828921b21c6c1da818d00264e9c90c8fbf03d601740a38062801f278400b800e800f046c4f08017001a001c2cf803500cd003e10c811a800f27840068001002e001c08d85a9001e007608d859f0b4a16a47338066800f046c00385ff0b52167c6c4801d031a10948418cb6803b046c2d4859f1b12420c1b94007823616a42cf8006802f27840068391023601fc00080170326059c869812d02b2055400e80230aa2046c32a87ef1f7e2a1408980e70006006c53c86b51ec606fc035805b209e5072011c023023500761c8811b03260564869801d00471434ace92f9049500761c8811b032605540b38a850226052c0ac8655013e10344d7827b22de2fac16d401793c200341c8811b00fe00042d485a50b3e567417680430dc2027c0e88013881a36249d492188003003408d89e100060e4c00e801700fe0bb400085a90b4a56740118013023209841338ffb007e00c43fe83ed034a0cb44da818906e500c608d9121006100fe2d486252b1a) (q (ReplayFast.packedGroup 4 0x1400140018236142c6038001000b001408d86231022143400a80108007002460380018002010c0ea800d00062d5453486a9159d002608d8177003a0004021800d002500160008043023616742cb8005019e003400a800b21fa0024170800e8013000402180088017046c2ce8597000a0054006850b0002010c001801705c2002c08d8005001a142c603864d019e13f42cb859d000205cc0018e6722161c6c3b980b900324cdc1cd9175011a13cc1b8909c803318141374017801a301c00081730086046c01081e916060e8473381091e6500560168000800b0034002400b83aa009450c89f50f3228aa002c11b000a002c219859d0b2e00740008043002700b4007400b823616740028597000205cc021800b27fa029438f874b0ee602e409380151e82004c01680208027046c0058005014a165c00081730e3e1d2c093804300250056000817300860e84009c2e11619002e08d85970b3a00040b9804303aa04940178e9918da006a002c00d0236167400180151ff6004c0008119000a002c12340058236000c38d85fd0b3a0014000804303aa00a40d08d10802b005400b80190236188c2ff8653034200040b987fd003e0fac011801d073d008e1c78fd71f520b1c04f401f8236167431180170bfe194c3f7806f0342004c00a800102e6) (ReplayFast.packedGroup 0 0x80071849000608d80012366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38527 : (runProg 6 (evenMask 217) (s38527,get4 s38527 0) p38527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h39 h44 h56 h60 h68 h72 h80 h88 h96 h103 h120 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u32 := (R (R (R (R (R Z5747 u56 56) u60 60) u96 96) u120 120) u124 124)
  have good : Claims4 f s38527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3314 u96 96) u120 120),Z7689,(R u1 Z3 1)⟩,⟨(R Z907 u17 17),Z5079,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1564 29),Z5801,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6680,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3538,Z7809,(R u65 Z239 65)⟩,⟨(R Z1091 u81 81),(R (R Z5205 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1849,Z6136,Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R Z7153 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z486,Z3758,Z486,Z486⟩,⟨Z1318,Z5389,Z1318,Z1318⟩,⟨(R u39 Z2032 39),(R (R Z6324 u44 44) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2754,(R Z7379 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u4 Z579 4),Z4925,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u32 Z1418 32),Z5558,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2224,Z6525,Z2224,Z2224⟩,⟨Z3015,(R Z7477 u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3352,Z7724,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z957 u17 17),Z5103,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u32 Z1629 32),(R (R Z5851 u60 60) u124 124),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u45 Z2398 45),(R Z6894 u44 44),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3585,Z7845,(R u72 Z286 72)⟩,⟨(R u88 Z1133 88),Z5241,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1906 109),Z6178,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),(R Z7198 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z506,Z3811,Z506,Z506⟩,⟨Z1348,(R (R Z5427 u56 56) u120 120),Z1348,Z1348⟩,⟨(R Z2133 u97 97),Z6366,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2787,(R Z7412 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4965,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1465 u96 96) u124 124),Z5618,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨Z2277,Z6564,Z2277,Z2277⟩,⟨(R Z3050 u124 124),Z7498,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3428,Z7746,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z986 u81 81),Z5132,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1755,Z5935,Z1755,Z1755⟩,⟨Z2466,Z6949,Z2466,Z2466⟩⟩,⟨⟨(R u72 Z331 72),Z3635,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1172 u24 24),(R (R Z5295 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z6232,Z1951,Z1951⟩,⟨(R u113 Z2617 113),Z7259,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z533,Z3857,Z533,Z533⟩,⟨Z1369,Z5479,Z1369,Z1369⟩,⟨Z2171,Z6416,Z2171,Z2171⟩,⟨(R u49 Z2901 49),(R Z7441 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z721 u80 80),Z5000,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1491 93),Z5673,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2308 45),Z6608,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3198,Z7544,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3488,Z7774,(R u4 Z155 4)⟩,⟨(R u88 Z1022 88),(R (R Z5180 u60 60) u124 124),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6082,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2506 113),Z7029,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5324 u60 60) u124 124),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u39 Z1978 39),Z6288,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7313 u44 44),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z556,Z3885,Z556,Z556⟩,⟨Z1400,Z5509,Z1400,Z1400⟩,⟨Z2189,Z6448,Z2189,Z2189⟩,⟨Z2978,(R Z7458 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z778,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z778,Z778⟩,⟨(R u29 Z1507 29),Z5707,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),(R Z6648 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3244,Z7592,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3318,Z7694,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z923,(R (R Z5085 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1568 29),(R (R Z5812 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6684,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3553,Z7817,Z267⟩,⟨Z1112,Z5210,Z1112,Z1112⟩,⟨Z1856,(R Z6144 u44 44),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7166,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z492,Z3763,Z492,Z492⟩,⟨Z1327,Z5407,Z1327,Z1327⟩,⟨(R u72 Z2069 72),(R Z6334 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2769,Z7396,Z2769,Z2769⟩⟩,⟨⟨Z595,Z4940,Z595,Z595⟩,⟨Z1427,(R (R Z5573 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2231,Z6534,Z2231,Z2231⟩,⟨Z3025,(R Z7481 u80 80),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z7731,(R u1 Z43 1)⟩,⟨Z967,Z5109,Z967,Z967⟩,⟨Z1712,(R (R Z5859 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u109 Z2420 109),(R Z6932 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z290,Z3595,Z7852,Z290⟩,⟨(R u88 Z1137 88),Z5252,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1925,Z6196,Z1925,Z1925⟩,⟨(R u49 Z2589 49),Z7204,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z510,Z3818,Z510,Z510⟩,⟨Z1352,Z5437,Z1352,Z1352⟩,⟨Z2146,Z6372,Z2146,Z2146⟩,⟨(R u39 Z2807 39),(R (R Z7416 u44 44) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z671,Z4970,Z671,Z671⟩,⟨(R u29 Z1472 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2286,(R Z6576 u44 44),Z2286,Z2286⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7516,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3452,(R Z7750 u44 44),(R u1 Z100 1)⟩,⟨(R u4 Z992 4),(R (R Z5154 u60 60) u124 124),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R Z1759 u97 97),Z6046,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2473,Z6984,Z2473,Z2473⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3644,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u88 Z1179 88),Z5301,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1961,Z6252,Z1961,Z1961⟩,⟨(R (R Z2649 u56 56) u60 60),Z7271,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z539,Z3873,Z539,Z539⟩,⟨Z1381,(R (R Z5491 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2176,(R Z6423 u44 44),Z2176,Z2176⟩,⟨(R u113 Z2927 113),(R Z7445 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z732,Z5023,Z732,Z732⟩,⟨(R u93 Z1495 93),Z5679,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6617,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3206,Z7552,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u8 8),Z3495,(R Z7781 u44 44),(R (R u4 Z164 4) u8 8)⟩,⟨Z1030,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z1030,Z1030⟩,⟨Z1821,Z6092,Z1821,Z1821⟩,⟨(R u113 Z2512 113),(R Z7071 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z460,Z3713,Z460,Z460⟩,⟨(R u29 Z1255 29),Z5345,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1984 39),(R Z6298 u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2708 113),Z7328,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z560,Z4906,Z560,Z560⟩,⟨Z1404,Z5520,Z1404,Z1404⟩,⟨Z2207,Z6500,Z2207,Z2207⟩,⟨Z2990,(R Z7462 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z784,(R (R Z5055 u60 60) u124 124),Z784,Z784⟩,⟨(R u93 Z1531 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6654,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3260,Z7608,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z7706,(R u65 Z24 65)⟩,⟨Z929,Z5090,Z929,Z929⟩,⟨(R u93 Z1592 93),Z5816,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6696,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3569,(R Z7824 u44 44),(R Z273 u8 8)⟩,⟨(R Z1119 u24 24),Z5220,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1867 u68 68),Z6152,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2555 113),(R Z7181 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z498,Z3773,Z498,Z498⟩,⟨Z1336,(R (R Z5413 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2083,(R Z6342 u80 80),Z2083,Z2083⟩,⟨Z2779,(R Z7402 u80 80),Z2779,Z2779⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z4949 u60 60) u124 124),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1442,(R (R Z5582 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2237,(R Z6544 u44 44),Z2237,Z2237⟩,⟨Z3042,(R Z7485 u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z7737,(R u65 Z67 65)⟩,⟨Z972,Z5114,Z972,Z972⟩,⟨(R Z1734 u33 33),(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2444,(R Z6937 u80 80),Z2444,Z2444⟩⟩,⟨⟨Z300,Z3615,Z300,Z300⟩,⟨Z1146,Z5268,Z1146,Z1146⟩,⟨Z1935,(R Z6208 u44 44),Z1935,Z1935⟩,⟨(R u113 Z2603 113),Z7240,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z517,Z3843,Z517,Z517⟩,⟨Z1356,Z5442,Z1356,Z1356⟩,⟨(R Z2158 u44 44),Z6386,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7422 u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z694,Z4977,Z694,Z694⟩,⟨(R u29 Z1483 29),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2292 u124 124),Z6584,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7523,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,Z7761,(R u65 Z125 65)⟩,⟨(R u4 Z999 4),(R (R Z5162 u60 60) u124 124),(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R Z1763 u97 97),Z6064,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2484 u80 80),Z6989,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3672,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u88 Z1183 88),(R (R Z5308 u56 56) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1967,(R Z6268 u44 44),Z1967,Z1967⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7296 u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z544,Z3877,Z544,Z544⟩,⟨Z1389,(R (R Z5496 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,⟨(R u113 Z2939 113),(R Z7449 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z750,Z5028,Z750,Z750⟩,⟨(R u93 Z1499 93),Z5692,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6628,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3211,Z7563,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z194,Z3501,Z7790,Z194⟩,⟨(R u29 Z1044 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u4 Z1828 4),(R Z6109 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2523 49),(R Z7078 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,Z3722,Z472,Z472⟩,⟨(R u93 Z1287 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1993 39),(R Z6307 u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2720 113),Z7356,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z564,Z4915,Z564,Z564⟩,⟨Z1409,Z5530,Z1409,Z1409⟩,⟨(R Z2212 u44 44),(R Z6508 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2994 u124 124),(R Z7467 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u32 Z793 32),Z5066,(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u93 Z1535 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6662,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3267,(R Z7615 u44 44),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3335,Z7711,Z35⟩,⟨(R Z933 u81 81),(R (R Z5099 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1604 u96 96),(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2394 45),Z6708,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z281,Z3577,Z7835,Z281⟩,⟨Z1127,(R (R Z5231 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1871,Z6164,Z1871,Z1871⟩,⟨Z2575,(R Z7191 u80 80),Z2575,Z2575⟩⟩,⟨⟨Z502,Z3795,Z502,Z502⟩,⟨Z1343,Z5417,Z1343,Z1343⟩,⟨(R u109 Z2115 109),(R Z6348 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2783 u120 120),(R Z7406 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4957,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5591,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2270,Z6552,Z2270,Z2270⟩,⟨(R Z3046 u124 124),Z7493,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3420,Z7742,(R u65 Z71 65)⟩,⟨Z982,(R (R Z5123 u56 56) u120 120),Z982,Z982⟩,⟨Z1750,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z1750,Z1750⟩,⟨(R Z2458 u44 44),(R Z6941 u80 80),(R Z2458 u44 44),(R Z2458 u44 44)⟩⟩,⟨⟨(R u39 Z320 39),Z3619,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1165,(R (R Z5281 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1943,Z6216,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7245,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z524,Z3852,Z524,Z524⟩,⟨Z1360,Z5452,Z1360,Z1360⟩,⟨(R Z2162 u44 44),Z6408,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7437 u44 44) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z715,Z4989,Z715,Z715⟩,⟨(R u93 Z1487 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),Z6596,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3182,Z7540,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,Z7770,(R u65 Z129 65)⟩,⟨(R u4 Z1009 4),(R (R Z5175 u60 60) u124 124),(R u4 Z1009 4),(R u4 Z1009 4)⟩,⟨Z1799,(R Z6074 u44 44),Z1799,Z1799⟩,⟨(R u49 Z2490 49),Z7010,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3682,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1193,Z5312,Z1193,Z1193⟩,⟨Z1973,Z6276,Z1973,Z1973⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7303 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z548,Z3881,Z548,Z548⟩,⟨Z1393,(R (R Z5505 u56 56) u120 120),Z1393,Z1393⟩,⟨Z2185,Z6436,Z2185,Z2185⟩,⟨Z2965,(R (R Z7454 u44 44) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5043 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2323 109),(R Z6636 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3234,Z7583,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3527,(R Z7798 u44 44),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z5199,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u4 Z1837 4),Z6126,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u49 Z2527 49),(R Z7088 u44 44),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z481,Z3738,Z481,Z481⟩,⟨Z1307,(R (R Z5379 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u39 Z1999 39),(R Z6314 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2742,Z7372,Z2742,Z2742⟩⟩,⟨⟨(R u4 Z570 4),Z4920,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1413,(R (R Z5548 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2219,Z6516,Z2219,Z2219⟩,⟨(R Z2998 u124 124),(R (R Z7472 u44 44) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z894,Z5071,Z894,Z894⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5796,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u109 Z2356 109),Z6672,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3293,Z7622,Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7690 u44 44),(R u1 Z5 1)⟩,⟨(R Z908 u17 17),Z5081,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1565 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6681,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z244,Z3540,Z7810,Z244⟩,⟨Z1095,Z5206,Z1095,Z1095⟩,⟨Z1850,Z6138,Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R Z7154 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z3759,Z488,Z488⟩,⟨Z1321,(R (R Z5399 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u39 Z2035 39),(R Z6326 u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2757 u56 56),Z7384,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u4 Z582 4),(R (R Z4933 u56 56) u120 120),(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u32 Z1419 32),(R (R Z5568 u56 56) u120 120),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2225,Z6526,Z2225,Z2225⟩,⟨Z3017,(R Z7478 u80 80),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,Z7725,(R u1 Z40 1)⟩,⟨(R Z959 u17 17),Z5105,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u32 (R Z1630 u24 24) 32),Z5852,(R u32 (R Z1630 u24 24) 32),(R u32 (R Z1630 u24 24) 32)⟩,⟨(R u109 Z2409 109),(R Z6902 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3586,Z7846,(R u72 Z287 72)⟩,⟨(R u88 Z1134 88),(R (R Z5243 u56 56) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1917 109),Z6184,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2586 49),(R Z7199 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z507,Z3813,Z507,Z507⟩,⟨Z1349,(R (R Z5428 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2136,Z6369,Z2136,Z2136⟩,⟨(R u39 Z2801 39),(R Z7413 u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4966,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2279,Z6568,Z2279,Z2279⟩,⟨Z3051,Z7500,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3430,Z7747,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z988 u81 81),(R (R Z5135 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1756,Z5942,Z1756,Z1756⟩,⟨Z2467,Z6951,Z2467,Z2467⟩⟩,⟨⟨(R u72 Z332 72),Z3639,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 Z1175 88),Z5296,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1956,(R Z6234 u80 80),Z1956,Z1956⟩,⟨Z2626,Z7266,Z2626,Z2626⟩⟩,⟨⟨Z534,Z3861,Z534,Z534⟩,⟨Z1370,Z5480,Z1370,Z1370⟩,⟨Z2172,Z6418,Z2172,Z2172⟩,⟨(R u49 Z2902 49),(R Z7442 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z722,Z5001,Z722,Z722⟩,⟨(R u93 Z1492 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z6610,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3199,Z7545,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3489,(R Z7776 u44 44),(R u4 Z161 4)⟩,⟨Z1024,Z5181,Z1024,Z1024⟩,⟨(R Z1815 u97 97),Z6084,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2507 113),Z7032,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3707,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5337 u60 60) u124 124),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z1981 39),Z6290,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7316,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,⟨Z1401,(R (R Z5517 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2203,Z6494,Z2203,Z2203⟩,⟨Z2979,(R Z7459 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u32 Z780 32),(R (R Z5052 u56 56) u120 120),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u29 Z1508 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R Z6649 u44 44),Z2329,Z2329⟩,⟨Z3246,Z7593,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7697,(R u65 Z19 65)⟩,⟨Z924,Z5086,Z924,Z924⟩,⟨(R u29 Z1569 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z6688,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3563,(R Z7818 u44 44),(R Z268 u8 8)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨Z1858,Z6146,Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z7169,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,Z3764,Z495,Z495⟩,⟨Z1328,(R (R Z5408 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u72 Z2071 72),(R Z6336 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2770,(R Z7398 u80 80),Z2770,Z2770⟩⟩,⟨⟨Z601,Z4942,Z601,Z601⟩,⟨(R u32 Z1430 32),(R (R Z5574 u60 60) u124 124),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,Z6536,Z2232,Z2232⟩,⟨Z3037,(R Z7482 u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z7733,(R u1 Z44 1)⟩,⟨Z968,(R (R Z5111 u56 56) u120 120),Z968,Z968⟩,⟨Z1723,(R (R Z5860 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u109 Z2421 109),(R Z6933 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z291,Z3596,Z291,Z291⟩,⟨Z1138,(R (R Z5254 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1930,Z6200,Z1930,Z1930⟩,⟨(R u49 Z2590 49),Z7207,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z511,Z3823,Z511,Z511⟩,⟨Z1353,(R (R Z5439 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2155,(R Z6374 u44 44),Z2155,Z2155⟩,⟨(R Z2809 u56 56),(R Z7417 u80 80),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z682,Z4972,Z682,Z682⟩,⟨(R u29 Z1473 29),Z5637,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2289 u124 124),Z6578,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7517,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,(R Z7753 u44 44),(R u1 Z102 1)⟩,⟨Z993,Z5158,Z993,Z993⟩,⟨(R Z1760 u97 97),Z6052,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2475,Z6986,Z2475,Z2475⟩⟩,⟨⟨(R u72 Z383 72),Z3647,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u88 Z1180 88),Z5302,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1962,Z6256,Z1962,Z1962⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z7277 u44 44),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z541,Z3874,Z541,Z541⟩,⟨Z1382,Z5492,Z1382,Z1382⟩,⟨Z2177,(R Z6424 u44 44),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7446 u44 44) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z745,(R (R Z5025 u56 56) u120 120),Z745,Z745⟩,⟨(R u93 Z1496 93),Z5687,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6619,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3207,Z7554,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3496,Z7783,(R u4 Z165 4)⟩,⟨(R u88 Z1033 88),(R (R Z5188 u56 56) u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u4 Z1822 4),Z6096,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2515 113),(R Z7074 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z466,Z3715,Z466,Z466⟩,⟨(R Z1278 u17 17),(R (R Z5349 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u39 Z1987 39),(R Z6300 u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2713 113),Z7345,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z561,Z4907,Z561,Z561⟩,⟨Z1406,Z5526,Z1406,Z1406⟩,⟨Z2209,Z6503,Z2209,Z2209⟩,⟨Z2991,(R Z7463 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u32 Z787 32),Z5056,(R u32 Z787 32),(R u32 Z787 32)⟩,⟨(R u93 Z1532 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6656,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3261,Z7609,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,Z7707,(R u65 Z25 65)⟩,⟨(R Z930 u81 81),Z5095,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1593 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2385 45),Z6697,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3572,(R Z7825 u44 44),(R u72 Z275 72)⟩,⟨(R u88 Z1122 88),Z5221,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1868 u68 68),Z6154,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2556 113),Z7182,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,Z3774,Z499,Z499⟩,⟨Z1337,(R (R Z5414 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u45 Z2084 45),(R Z6343 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,(R Z7403 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4952,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1447,(R (R Z5584 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2238,Z6546,Z2238,Z2238⟩,⟨Z3043,(R Z7486 u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,Z7738,(R u65 Z68 65)⟩,⟨Z979,Z5115,Z979,Z979⟩,⟨(R Z1735 u33 33),(R (R Z5864 u56 56) u120 120),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2455,(R Z6938 u80 80),Z2455,Z2455⟩⟩,⟨⟨Z314,Z3616,Z314,Z314⟩,⟨Z1148,(R (R Z5273 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1936,Z6210,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R Z7241 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z518,Z3847,Z518,Z518⟩,⟨Z1357,Z5447,Z1357,Z1357⟩,⟨(R Z2159 u44 44),Z6398,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2835 u120 120),(R Z7434 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z695,Z4978,Z695,Z695⟩,⟨(R u93 Z1484 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u124 124),Z6586,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3158,Z7527,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7762,(R u65 Z126 65)⟩,⟨(R u4 Z1003 4),Z5163,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨(R Z2485 u80 80),Z6991,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z406,Z3675,Z406,Z406⟩,⟨(R u88 Z1184 88),(R (R Z5309 u56 56) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7297 u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z545,Z3878,Z545,Z545⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨Z2182,Z6430,Z2182,Z2182⟩,⟨Z2942,(R Z7451 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z767,(R (R Z5038 u56 56) u120 120),Z767,Z767⟩,⟨Z1500,(R (R Z5694 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z6630 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3216,Z7580,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3503,Z7792,(R u1 Z195 1)⟩,⟨(R u29 Z1056 29),Z5192,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,(R Z6110 u80 80),Z1830,Z1830⟩,⟨(R u49 Z2524 49),(R Z7080 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,Z3733,Z475,Z475⟩,⟨(R u93 Z1292 93),Z5362,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1995 39),(R Z6308 u80 80),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2726 113),Z7358,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,(R (R Z4917 u56 56) u120 120),Z565,Z565⟩,⟨Z1410,Z5531,Z1410,Z1410⟩,⟨(R Z2214 u44 44),Z6510,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2995 u124 124),(R (R Z7468 u44 44) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u32 Z796 32),Z5067,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u93 Z1536 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6664,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u32 Z3268 32),(R Z7617 u44 44),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3337,(R Z7714 u44 44),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z934 u81 81),Z5100,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u32 Z1625 32),(R (R Z5848 u56 56) u120 120),(R u32 Z1625 32),(R u32 Z1625 32)⟩,⟨(R u45 Z2395 45),Z6709,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z282,Z3578,Z7839,Z282⟩,⟨Z1128,(R (R Z5232 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6168,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2576 49),(R Z7194 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z503,Z3797,Z503,Z503⟩,⟨Z1344,Z5418,Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2784 u120 120),(R Z7407 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4962 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5595 u60 60) u124 124),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2272,Z6554,Z2272,Z2272⟩,⟨(R Z3047 u124 124),(R Z7494 u44 44),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3422,Z7743,(R Z87 u68 68)⟩,⟨(R Z983 u81 81),(R (R Z5124 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1751,(R (R Z5871 u56 56) u120 120),Z1751,Z1751⟩,⟨Z2459,(R Z6942 u80 80),Z2459,Z2459⟩⟩,⟨⟨(R Z321 u8 8),Z3620,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1167,(R (R Z5282 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1945,Z6218,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z7246,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z525,Z3854,Z525,Z525⟩,⟨Z1362,Z5453,Z1362,Z1362⟩,⟨Z2164,Z6410,Z2164,Z2164⟩,⟨(R Z2839 u103 103),(R Z7438 u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z718 u80 80),Z4990,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1488 93),Z5652,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6600,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3183,Z7541,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7771,(R u65 Z130 65)⟩,⟨(R u88 Z1016 88),Z5176,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1800,(R Z6076 u44 44),Z1800,Z1800⟩,⟨(R u49 Z2492 49),(R Z7016 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1200,Z5313,Z1200,Z1200⟩,⟨Z1974,Z6278,Z1974,Z1974⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7305 u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z550,Z3882,Z550,Z550⟩,⟨Z1394,(R (R Z5506 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2186,Z6440,Z2186,Z2186⟩,⟨(R Z2969 u60 60),(R Z7455 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5044 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z5704 u56 56) u120 120),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u109 Z2324 109),(R Z6640 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3235,Z7584,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3528,(R Z7799 u44 44),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z5201,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6128,Z1845,Z1845⟩,⟨(R u49 Z2528 49),(R Z7130 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z482,Z3739,Z482,Z482⟩,⟨Z1309,Z5380,Z1309,Z1309⟩,⟨(R u39 Z2001 39),(R Z6316 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2743,Z7373,Z2743,Z2743⟩⟩,⟨⟨Z571,Z4921,Z571,Z571⟩,⟨(R u32 Z1414 32),(R (R Z5555 u56 56) u120 120),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2220,Z6518,Z2220,Z2220⟩,⟨Z2999,(R (R Z7473 u44 44) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z904 u17 17),Z5072,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z5798 u56 56) u120 120),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2357 109),Z6674,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7625,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3316 u96 96) u120 120) u124 124),Z7692,(R u1 Z8 1)⟩,⟨Z920,Z5082,Z920,Z920⟩,⟨(R u29 Z1566 29),Z5805,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z6682,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3542,Z7811,Z247⟩,⟨Z1101,Z5207,Z1101,Z1101⟩,⟨Z1852,Z6140,Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z7157 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z489,Z3760,Z489,Z489⟩,⟨Z1322,(R (R Z5400 u60 60) u124 124),Z1322,Z1322⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6328 u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2759,Z7390,Z2759,Z2759⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4934 u60 60) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1424 32),(R (R Z5569 u60 60) u124 124),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,Z6528,Z2229,Z2229⟩,⟨Z3018,(R Z7479 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z7726,(R u1 Z41 1)⟩,⟨(R Z960 u17 17),Z5106,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u32 (R Z1631 u24 24) 32),(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),(R u32 (R Z1631 u24 24) 32),(R u32 (R Z1631 u24 24) 32)⟩,⟨(R u109 Z2411 109),Z6906,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3589,Z7847,(R u72 Z288 72)⟩,⟨(R u88 Z1135 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6192,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),(R Z7200 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z508,Z3814,Z508,Z508⟩,⟨Z1350,Z5429,Z1350,Z1350⟩,⟨Z2144,Z6370,Z2144,Z2144⟩,⟨(R u39 Z2803 39),(R Z7414 u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4967,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2281,Z6572,Z2281,Z2281⟩,⟨Z3105,Z7514,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3434,(R Z7748 u44 44),(R u4 (R u1 Z92 1) 4)⟩,⟨Z989,Z5137,Z989,Z989⟩,⟨Z1757,Z6036,Z1757,Z1757⟩,⟨Z2469,Z6953,Z2469,Z2469⟩⟩,⟨⟨(R u72 Z334 72),Z3641,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1177 88),(R (R Z5299 u56 56) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1957,Z6238,Z1957,Z1957⟩,⟨Z2628,Z7267,Z2628,Z2628⟩⟩,⟨⟨Z536,Z3866,Z536,Z536⟩,⟨Z1377,Z5488,Z1377,Z1377⟩,⟨Z2173,Z6420,Z2173,Z2173⟩,⟨(R u49 Z2907 49),(R Z7443 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z724,Z5015,Z724,Z724⟩,⟨(R u93 Z1493 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6612,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R Z7546 u44 44),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3491,(R Z7777 u44 44),(R (R u4 Z162 4) u8 8)⟩,⟨(R u88 Z1026 88),Z5182,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6086,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2508 113),Z7033,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z455,Z3708,Z455,Z455⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z5339,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨(R u39 Z1982 39),Z6292,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2681,Z7323,Z2681,Z2681⟩⟩,⟨⟨Z558,Z4904,Z558,Z558⟩,⟨Z1402,(R (R Z5518 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2204,Z6496,Z2204,Z2204⟩,⟨Z2982,(R Z7460 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z781,(R (R Z5053 u56 56) u120 120),Z781,Z781⟩,⟨(R u29 Z1509 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R Z6651 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3258,Z7606,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,Z7701,(R u65 Z20 65)⟩,⟨Z926,Z5087,Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2382,Z6692,Z2382,Z2382⟩⟩,⟨⟨(R Z269 u8 8),Z3564,(R Z7819 u44 44),(R Z269 u8 8)⟩,⟨(R Z1116 u24 24),(R (R Z5218 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1861,Z6148,Z1861,Z1861⟩,⟨(R u113 Z2553 113),Z7177,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z496,Z3765,Z496,Z496⟩,⟨Z1330,(R (R Z5409 u60 60) u124 124),Z1330,Z1330⟩,⟨(R u72 Z2074 72),(R Z6338 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2777,(R Z7400 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z607,Z4946,Z607,Z607⟩,⟨(R Z1437 u60 60),Z5576,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2235,Z6540,Z2235,Z2235⟩,⟨Z3038,(R Z7483 u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,(R Z7734 u44 44),(R u1 Z45 1)⟩,⟨Z970,(R (R Z5112 u60 60) u124 124),Z970,Z970⟩,⟨Z1729,(R (R Z5861 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u109 Z2424 109),(R Z6935 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z293,Z3613,Z293,Z293⟩,⟨Z1139,(R (R Z5255 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1931,Z6204,Z1931,Z1931⟩,⟨(R u49 Z2591 49),Z7238,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨Z1354,(R (R Z5440 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2156,Z6378,Z2156,Z2156⟩,⟨Z2828,(R Z7419 u80 80),Z2828,Z2828⟩⟩,⟨⟨Z692,(R (R Z4975 u56 56) u120 120),Z692,Z692⟩,⟨(R u29 Z1475 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2290,Z6580,Z2290,Z2290⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7518,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3455,Z7755,(R u1 Z103 1)⟩,⟨(R u4 Z997 4),Z5159,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨(R Z1761 u97 97),Z6060,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2478,Z6987,Z2478,Z2478⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3649,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u88 Z1181 88),(R (R Z5304 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1963,Z6260,Z1963,Z1963⟩,⟨(R Z2651 u56 56),Z7285,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z542,Z3875,Z542,Z542⟩,⟨Z1383,Z5493,Z1383,Z1383⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,⟨(R u113 Z2933 113),(R Z7447 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z747,(R (R Z5026 u60 60) u124 124),Z747,Z747⟩,⟨(R u93 Z1497 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6620,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3208,Z7556,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R u4 Z166 4) u8 8),Z3498,Z7786,(R (R u4 Z166 4) u8 8)⟩,⟨(R Z1039 u68 68),(R (R Z5189 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1824,Z6100,Z1824,Z1824⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7075 u44 44) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z469,Z3716,Z469,Z469⟩,⟨(R u93 Z1281 93),Z5353,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1989 39),(R Z6305 u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2714 113),Z7349,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z562,Z4912,Z562,Z562⟩,⟨Z1407,(R (R Z5528 u56 56) u120 120),Z1407,Z1407⟩,⟨(R Z2210 u44 44),Z6504,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2992,(R Z7464 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u32 Z789 32),Z5057,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u93 Z1533 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6658,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,Z7611,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,Z7708,(R u65 Z28 65)⟩,⟨(R Z931 u81 81),Z5096,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1594 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2386 45),Z6700,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3574,(R Z7832 u44 44),(R u72 Z276 72)⟩,⟨(R u88 Z1124 88),Z5226,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1869 u68 68),Z6156,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2557 113),Z7184,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z3793,Z500,Z500⟩,⟨Z1341,(R (R Z5415 u60 60) u124 124),Z1341,Z1341⟩,⟨(R Z2107 u33 33),(R Z6344 u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2781 u120 120),(R (R Z7404 u44 44) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4953,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1453,(R (R Z5585 u60 60) u124 124),Z1453,Z1453⟩,⟨Z2241,Z6548,Z2241,Z2241⟩,⟨Z3044,(R Z7487 u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,Z7740,(R u65 Z69 65)⟩,⟨Z980,Z5118,Z980,Z980⟩,⟨(R Z1736 u33 33),(R (R Z5865 u56 56) u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2456 u44 44),(R (R Z6939 u44 44) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u39 Z315 39),Z3617,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1160,(R (R Z5274 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1937,Z6212,Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z7242,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z519,Z3848,Z519,Z519⟩,⟨Z1358,Z5448,Z1358,Z1358⟩,⟨(R Z2160 u44 44),Z6400,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7435 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z696,Z4981,Z696,Z696⟩,⟨(R u93 Z1485 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6588,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3169,Z7531,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z7767,(R u65 Z127 65)⟩,⟨Z1004,Z5172,Z1004,Z1004⟩,⟨(R u39 Z1770 39),Z6068,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R Z2486 u80 80),(R Z6994 u44 44),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u1 Z408 1),Z3677,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1187,(R (R Z5310 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1971,Z6272,Z1971,Z1971⟩,⟨Z2664,(R (R Z7300 u44 44) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z546,Z3879,Z546,Z546⟩,⟨Z1391,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z1391,Z1391⟩,⟨Z2183,Z6432,Z2183,Z2183⟩,⟨Z2946,(R Z7452 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z769,(R (R Z5039 u60 60) u124 124),Z769,Z769⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z5695 u60 60) u124 124),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2321 109),(R Z6632 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3232,(R Z7581 u44 44),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3505,Z7793,(R u1 Z206 1)⟩,⟨(R u93 Z1070 93),Z5194,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u4 Z1831 4),Z6114,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u49 Z2525 49),(R Z7081 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z478,Z3735,Z478,Z478⟩,⟨(R u93 Z1293 93),Z5373,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),(R Z6310 u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2731,Z7360,Z2731,Z2731⟩⟩,⟨⟨(R u4 Z567 4),(R (R Z4918 u60 60) u124 124),(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1411,Z5542,Z1411,Z1411⟩,⟨Z2217,Z6512,Z2217,Z2217⟩,⟨(R Z2996 u124 124),(R (R Z7469 u44 44) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z5069 u56 56) u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1552 u96 96),(R (R Z5786 u60 60) u124 124),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2338 45),Z6668,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u32 Z3274 32),Z7618,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3339,Z7718,(R u4 (R u1 Z37 1) 4)⟩,⟨Z936,Z5101,Z936,Z936⟩,⟨(R u32 (R Z1627 u24 24) 32),(R (R Z5849 u56 56) u120 120),(R u32 (R Z1627 u24 24) 32),(R u32 (R Z1627 u24 24) 32)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6710,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3581,Z7841,(R u72 Z284 72)⟩,⟨Z1131,Z5233,Z1131,Z1131⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6170,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2577 49),(R (R Z7195 u44 44) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z504,Z3799,Z504,Z504⟩,⟨Z1345,Z5419,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,(R Z7409 u80 80),Z2785,Z2785⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4963 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1463 u124 124),Z5597,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2273,Z6556,Z2273,Z2273⟩,⟨(R Z3048 u124 124),Z7495,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3424,Z7744,Z88⟩,⟨(R Z984 u81 81),Z5126,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1753,(R (R Z5872 u60 60) u124 124),Z1753,Z1753⟩,⟨(R Z2460 u44 44),(R Z6944 u80 80),(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u72 Z328 72),Z3632,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1169 u24 24),Z5292,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,Z6220,Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z7247,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z528,Z3855,Z528,Z528⟩,⟨Z1365,Z5474,Z1365,Z1365⟩,⟨Z2165,Z6412,Z2165,Z2165⟩,⟨Z2893,(R Z7439 u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z719 u80 80),Z4993,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1489 93),Z5666,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),(R Z6604 u44 44),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3195,Z7542,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3467,Z7772,(R Z139 u68 68)⟩,⟨Z1017,Z5177,Z1017,Z1017⟩,⟨(R (R Z1812 u97 97) u103 103),Z6078,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2496 49),(R Z7018 u44 44),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1228 88),Z5318,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1975,Z6280,Z1975,Z1975⟩,⟨(R Z2677 u120 120),(R Z7306 u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z551,Z3883,Z551,Z551⟩,⟨Z1395,(R (R Z5507 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2187,Z6444,Z2187,Z2187⟩,⟨(R Z2970 u60 60),(R Z7456 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5047 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),(R Z6642 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,Z7587,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3531,Z7803,(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z5203,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R u49 Z2529 49),(R Z7138 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z483,Z3741,Z483,Z483⟩,⟨Z1315,Z5381,Z1315,Z1315⟩,⟨Z2030,(R Z6318 u80 80),Z2030,Z2030⟩,⟨Z2744,Z7374,Z2744,Z2744⟩⟩,⟨⟨(R u4 Z573 4),Z4923,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1415,(R (R Z5556 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2222,Z6520,Z2222,Z2222⟩,⟨Z3011,(R Z7474 u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z905 u17 17),Z5073,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z5799 u60 60) u124 124),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u109 Z2358 109),Z6676,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7629,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3317,Z7693,(R u1 Z12 1)⟩,⟨Z922,(R (R Z5084 u56 56) u120 120),Z922,Z922⟩,⟨(R u29 Z1567 29),(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6683,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z256,Z3543,Z7816,Z256⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨Z1855,(R Z6142 u44 44),Z1855,Z1855⟩,⟨(R u113 Z2550 113),Z7165,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z491,Z3762,Z491,Z491⟩,⟨Z1323,(R (R Z5405 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2067,(R Z6330 u80 80),Z2067,Z2067⟩,⟨Z2768,Z7394,Z2768,Z2768⟩⟩,⟨⟨Z594,Z4939,Z594,Z594⟩,⟨(R u32 Z1425 32),Z5571,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6532,Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R Z7480 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7728,(R u1 Z42 1)⟩,⟨(R Z962 u17 17),Z5108,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u32 (R Z1632 u24 24) 32),(R (R Z5858 u56 56) u120 120),(R u32 (R Z1632 u24 24) 32),(R u32 (R Z1632 u24 24) 32)⟩,⟨(R u109 Z2412 109),Z6924,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3591,Z7851,(R u72 Z289 72)⟩,⟨(R u88 Z1136 88),Z5245,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1924,Z6194,Z1924,Z1924⟩,⟨(R u49 Z2588 49),(R Z7201 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z509,Z3816,Z509,Z509⟩,⟨Z1351,Z5430,Z1351,Z1351⟩,⟨Z2145,Z6371,Z2145,Z2145⟩,⟨(R u39 Z2804 39),(R Z7415 u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4969,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5632,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2283,(R Z6574 u44 44),Z2283,Z2283⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7515 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3451,(R Z7749 u44 44),(R u1 Z99 1)⟩,⟨Z991,(R (R Z5153 u56 56) u120 120),Z991,Z991⟩,⟨Z1758,(R Z6042 u80 80),Z1758,Z1758⟩,⟨Z2472,Z6982,Z2472,Z2472⟩⟩,⟨⟨(R Z352 u103 103),Z3642,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1178 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,⟨Z2644,Z7268,Z2644,Z2644⟩⟩,⟨⟨Z537,Z3868,Z537,Z537⟩,⟨Z1380,(R (R Z5490 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2174,(R Z6422 u44 44),Z2174,Z2174⟩,⟨(R u113 Z2921 113),(R Z7444 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z729,Z5022,Z729,Z729⟩,⟨(R u93 Z1494 93),Z5678,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6616,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3205,(R Z7548 u44 44),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u8 8),Z3493,(R Z7778 u44 44),(R (R u4 Z163 4) u8 8)⟩,⟨(R u88 Z1028 88),(R (R Z5184 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1818,Z6088,Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R Z7053 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,⟨Z1254,Z5342,Z1254,Z1254⟩,⟨(R u39 Z1983 39),(R Z6294 u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2682 49),(R Z7325 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z559,Z4905,Z559,Z559⟩,⟨Z1403,Z5519,Z1403,Z1403⟩,⟨Z2205,Z6498,Z2205,Z2205⟩,⟨Z2989,(R (R Z7461 u44 44) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u32 Z783 32),(R (R Z5054 u60 60) u124 124),(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u29 Z1510 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R Z6652 u44 44),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3259,Z7607,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,Z7702,(R u65 Z21 65)⟩,⟨Z927,Z5089,Z927,Z927⟩,⟨(R u93 Z1591 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2383 45),Z6694,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3566,(R Z7823 u44 44),(R Z270 u8 8)⟩,⟨(R Z1117 u24 24),(R (R Z5219 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1866 u68 68),Z6150,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2554 113),Z7180,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z497,Z3767,Z497,Z497⟩,⟨Z1335,(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),Z1335,Z1335⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6341 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2778,(R Z7401 u80 80),Z2778,Z2778⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4948 u56 56) u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1441,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1441,Z1441⟩,⟨Z2236,(R Z6542 u44 44),Z2236,Z2236⟩,⟨Z3041,(R Z7484 u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,Z7735,(R u65 Z66 65)⟩,⟨Z971,Z5113,Z971,Z971⟩,⟨Z1730,Z5862,Z1730,Z1730⟩,⟨Z2435,(R Z6936 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z298,Z3614,Z298,Z298⟩,⟨Z1140,Z5257,Z1140,Z1140⟩,⟨Z1934,(R Z6206 u44 44),Z1934,Z1934⟩,⟨(R u113 Z2602 113),Z7239,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z513,Z3842,Z513,Z513⟩,⟨Z1355,Z5441,Z1355,Z1355⟩,⟨(R Z2157 u44 44),Z6382,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2831,(R Z7421 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z693,(R (R Z4976 u60 60) u124 124),Z693,Z693⟩,⟨(R u29 Z1477 29),Z5642,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u124 124),Z6582,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7521,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3456,Z7758,(R u1 Z104 1)⟩,⟨Z998,(R (R Z5161 u56 56) u120 120),Z998,Z998⟩,⟨(R Z1762 u97 97),Z6062,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2483 u80 80),Z6988,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3651,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u88 Z1182 88),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1966,(R Z6266 u44 44),Z1966,Z1966⟩,⟨(R Z2652 u60 60),Z7289,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z543,Z3876,Z543,Z543⟩,⟨Z1388,(R (R Z5495 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2179,Z6427,Z2179,Z2179⟩,⟨(R u113 Z2934 113),(R Z7448 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z748,Z5027,Z748,Z748⟩,⟨(R u93 Z1498 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6624,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,Z7559,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R u4 Z167 4) u8 8),Z3500,Z7789,(R (R u4 Z167 4) u8 8)⟩,⟨Z1042,(R (R Z5190 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u4 Z1825 4),Z6102,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2522,(R Z7076 u80 80),Z2522,Z2522⟩⟩,⟨⟨Z471,Z3719,Z471,Z471⟩,⟨(R u93 Z1286 93),Z5357,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1990 39),(R Z6306 u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2719 113),Z7352,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z563,Z4914,Z563,Z563⟩,⟨Z1408,(R (R Z5529 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2211 u44 44),(R Z6506 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2993 u124 124),(R Z7466 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z790,Z5064,Z790,Z790⟩,⟨(R u93 Z1534 93),(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6660,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3264,(R Z7612 u44 44),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3333,Z7709,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z932 u81 81),(R (R Z5098 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1595 93),Z5842,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6704,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3575,Z7834,(R u72 Z277 72)⟩,⟨(R u88 Z1125 88),Z5229,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1870 u68 68),Z6160,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2558 113),Z7187,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z501,Z3794,Z501,Z501⟩,⟨Z1342,(R (R Z5416 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u109 Z2110 109),(R Z6346 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2782 u120 120),(R Z7405 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z618,Z4954,Z618,Z618⟩,⟨(R Z1460 u96 96),Z5586,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2269,Z6550,Z2269,Z2269⟩,⟨Z3045,Z7490,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R Z7741 u44 44),(R u65 Z70 65)⟩,⟨Z981,Z5121,Z981,Z981⟩,⟨Z1749,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1749,Z1749⟩,⟨(R Z2457 u44 44),(R Z6940 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u39 Z316 39),Z3618,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1164,Z5279,Z1164,Z1164⟩,⟨Z1940,Z6214,Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z7244,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z522,Z3850,Z522,Z522⟩,⟨Z1359,(R (R Z5451 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2161,Z6406,Z2161,Z2161⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7436 u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z714,(R (R Z4988 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1486 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6592,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3181,(R Z7539 u44 44),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R Z7769 u44 44),(R u65 Z128 65)⟩,⟨(R u4 Z1005 4),(R (R Z5174 u56 56) u120 120),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R Z1789 u33 33),Z6072,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2487 u80 80),Z7001,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u1 Z415 1),Z3680,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1190,(R (R Z5311 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1972,Z6274,Z1972,Z1972⟩,⟨Z2670,(R Z7301 u80 80),Z2670,Z2670⟩⟩,⟨⟨Z547,Z3880,Z547,Z547⟩,⟨Z1392,(R (R Z5504 u56 56) u120 120),Z1392,Z1392⟩,⟨Z2184,Z6434,Z2184,Z2184⟩,⟨Z2952,(R Z7453 u80 80),Z2952,Z2952⟩⟩,⟨⟨(R Z771 u80 80),Z5041,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5697,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2322 109),(R Z6634 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3233,Z7582,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3506,(R Z7797 u44 44),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z5198,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u4 Z1834 4),Z6120,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u49 Z2526 49),Z7087,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z480,Z3737,Z480,Z480⟩,⟨(R Z1304 u81 81),(R (R Z5378 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1998 39),(R Z6312 u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2734,Z7371,Z2734,Z2734⟩⟩,⟨⟨Z568,Z4919,Z568,Z568⟩,⟨Z1412,(R (R Z5547 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2218,Z6514,Z2218,Z2218⟩,⟨Z2997,(R (R Z7470 u44 44) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z883,(R (R Z5070 u60 60) u124 124),Z883,Z883⟩,⟨Z1553,(R (R Z5787 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6670,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u32 Z3280 32),Z7620,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3351,Z7722,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,Z5102,Z941,Z941⟩,⟨(R u32 (R Z1628 u24 24) 32),(R (R Z5850 u60 60) u124 124),(R u32 (R Z1628 u24 24) 32),(R u32 (R Z1628 u24 24) 32)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6712,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3582,Z7844,(R u72 Z285 72)⟩,⟨(R u88 Z1132 88),Z5234,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1905 109),(R Z6174 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),(R Z7196 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z505,Z3800,Z505,Z505⟩,⟨Z1347,Z5424,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6362,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2786 u120 120),(R Z7410 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4964,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5614 u60 60) u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨Z2275,Z6560,Z2275,Z2275⟩,⟨(R Z3049 u124 124),Z7496,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3427,Z7745,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z985 u81 81),Z5131,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1754,(R Z5926 u44 44),Z1754,Z1754⟩,⟨(R Z2461 u44 44),(R Z6945 u80 80),(R Z2461 u44 44),(R Z2461 u44 44)⟩⟩,⟨⟨(R u72 Z329 72),Z3633,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1170 u24 24),(R (R Z5294 u56 56) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1948,Z6228,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z7253,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z3856,Z531,Z531⟩,⟨Z1368,(R (R Z5478 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2170,Z6414,Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R Z7440 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4999 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6606,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3197,Z7543,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3471,Z7773,(R u4 Z150 4)⟩,⟨(R u88 Z1020 88),(R (R Z5179 u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6080,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7021 u44 44),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3697,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5323 u56 56) u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1976,Z6284,Z1976,Z1976⟩,⟨(R Z2678 u124 124),Z7312,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z555,Z3884,Z555,Z555⟩,⟨Z1396,Z5508,Z1396,Z1396⟩,⟨Z2188,Z6446,Z2188,Z2188⟩,⟨(R Z2972 u60 60),(R Z7457 u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z776,(R (R Z5048 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1506 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),(R Z6644 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3242,(R Z7590 u44 44),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3536,Z7807,(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z6134,Z1847,Z1847⟩,⟨(R u49 Z2530 49),(R Z7152 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z485,Z3756,Z485,Z485⟩,⟨Z1316,(R (R Z5387 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u39 Z2031 39),(R (R Z6322 u44 44) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2751,(R Z7377 u44 44),Z2751,Z2751⟩⟩,⟨⟨(R u4 Z576 4),Z4924,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1416,Z5557,Z1416,Z1416⟩,⟨Z2223,Z6524,Z2223,Z2223⟩,⟨Z3012,(R Z7475 u80 80),Z3012,Z3012⟩⟩,⟨⟨(R Z906 u17 17),Z5075,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u32 (R u29 Z1557 29) 32),Z5800,(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u109 Z2359 109),Z6678,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7631,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38527 ok38527)
