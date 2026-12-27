import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s29001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 7895909108658213191704) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 1044920335097200652) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 792724797103849504) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205138888510980100) (lf 3441023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 9371756723147742019612) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 882796796832153638) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017663206) (lf 17181229094) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 26939175854093) (lf 13423108168) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702673) (lf 123158724870216) (lf 11879702673) (lf 11879702673)) (node (lf 15034097808) (lf 828737101985218568) (lf 15034097808) (lf 15034097808)) (node (lf 16577896633) (lf 17181769832) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 1405158271937314840) (lf 9371900851529957670964) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728715) (lf 1153029266276384782) (lf 1728715) (lf 1728715)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 7084324427007554584600) (lf 15369347237) (lf 15369347237)) (node (lf 11806208975238779568160) (lf 936833944174329870) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369543845) (lf 1107982273275625504) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490069641) (lf 864780748316999696) (lf 13490069641) (lf 13490069641)) (node (lf 6936768500368374268044) (lf 1008892084881031196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 1062946279485440048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1657385143260479568) (lf 134152230699056) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114908697059469) (lf 17046683715) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 7822230229749414133804) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544200348022960848916) (lf 129751499767816) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1007723)) (node (node (lf 963870385950048390) (lf 98965710602256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416622745) (lf 1144019866924712000) (lf 12416622745) (lf 12416622745)) (node (lf 1810589) (lf 9932374036) (lf 1810589) (lf 1810589)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 963853888912982040) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 738675561106538518) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 15972810784) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 1144021517937393688) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 100067235512366) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 1107993270875504708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007283) (lf 108864805060676) (lf 2007283) (lf 2007283))) (node (node (lf 12013723795) (lf 900827139535339566) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8265096202707324796972) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 1098955282677235724) (lf 47834326425623) (lf 47834326425623)) (lf 1153061708850118878)) (node (node (lf 101715094462601) (lf 6715398548333900709904) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558540946620442) (lf 96767426125872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348640) (lf 17181081620) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522861))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 15637717129) (lf 139648446742556) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821732469624815622) (lf 1269792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986469458493610) (lf 135250937036836) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1171471) (lf 1144021518205829148) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 16375832692) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 130855172161606) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657349) (lf 116553870311491) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418967) (lf 9371954891426951331886) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 882783596853854222) (lf 1007709) (lf 1007709)) (lf 3195139)) (node (node (lf 85837127663781805736280076) (lf 7822284257551779889168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 1071941932593037320) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 114359276273686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277113)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 1098963530625744908) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 936839987327189024) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 734170311808974864) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 8264961085922410414108) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1044926383417786406) (lf 57729796874249) (lf 57729796874249)) (node (lf 139654017630382) (lf 9076626843361478115376) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 26940249612303) (lf 622659) (lf 26940249612303) (lf 26940249612303)) (node (lf 106114751766673) (lf 15033172044) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 1153012773199069192) (lf 5839167571) (lf 5839167571)) (node (lf 17248985321) (lf 17181802604) (lf 17248985321) (lf 17248985321))) (node (node (lf 47832446984211) (lf 9371630615761105649680) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 864791189114060854) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 9076734911060837531662) (lf 1810525) (lf 1810525)) (lf 3408145))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 6715425574329711493144) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 1071941932995690510) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047274567) (lf 1098979471933243424) (lf 7047274567) (lf 7047274567))) (node (node (lf 80396297311661228071944203) (lf 734172511369134104) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 9371954881531346681884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 882806692436803640) (lf 630859) (lf 630859)) (node (lf 1657384043480219696) (lf 1153051258790969392) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 114908697043081) (lf 810742501865848876) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 8264961094718503436332) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509764628) (lf 1153049057083326472) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 140753864720572)) (node (node (lf 31337759301653) (lf 9664299024) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515673) (lf 9371954901322555981888) (lf 1515673) (lf 1515673)) (node (lf 8523620447) (lf 140747420729364) (lf 8523620447) (lf 8523620447)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 11879637157) (lf 9371909843336049639448) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 936833944711200790) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 774708756574732316) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221931) (lf 116559910174766) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449747471) (lf 1044943975603830854) (lf 7449747471) (lf 7449747471)) (node (lf 2007253) (lf 127556503011396) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465171) (lf 819754099167117364) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 8264952088618760306734) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 96766418878476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105599)) (node (node (lf 101165338640520) (lf 7895990169053459496976) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548443) (lf 130852286586990) (lf 1548443) (lf 1548443)) (node (lf 141302345490641) (lf 828744798566613014) (lf 141302345490641) (lf 141302345490641)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 828759099600830600) (lf 7895981168451274506268) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023044231) (lf 747687708499165220) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315497005) (lf 9076590809066900946982) (lf 7315497005) (lf 7315497005))) (node (node (lf 9961448974183116652550) (lf 11677491246) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737416622097) (lf 117659958689846) (lf 35737416622097) (lf 35737416622097)) (node (lf 663569) (lf 1062977065811017832) (lf 663569) (lf 663569)) (node (lf 17114783927) (lf 1153049061244076102) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108257235077) (lf 123158389325900) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 8264961099116549947444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 1044913185855111182) (lf 778267) (lf 778267)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 7822320286348798918672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 698140415009931276) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 130851950936086) (lf 1876163) (lf 1876163)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 698140415144149006) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 1098969576328445984) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 13087408144) (lf 13490004103) (lf 13490004103)) (node (lf 90673421184014633310388236) (lf 7822284264148849655836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035271) (lf 1107976778201088038) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976881) (lf 108863462883376) (lf 7449976881) (lf 7449976881))) (node (node (lf 44531361882121) (lf 14228676692) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 139652204838996) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 101164197019656) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134952) (lf 1153051262549065832) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100615582834823) (lf 6715317483540607893520) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 1144014369366573110) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 17181032462) (lf 6241820749) (lf 6241820749)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 882790749048438804) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 1044943972181000224) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 105564659515436) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162629) (lf 1071957876786708536) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 107764488110136) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674638247921714299016) (lf 900827139401121836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973625493) (lf 8265006130714777223212) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364932) (lf 81373255860236) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14093884496544902529118)) (node (node (lf 18143619751945) (lf 139647641436176) (lf 18143619751945) (lf 18143619751945)) (node (lf 499739) (lf 1008922871206674508) (lf 499739) (lf 499739)) (node (lf 15101321431) (lf 1153022669609173012) (lf 15101321431) (lf 15101321431)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 15637815463) (lf 98966515908636) (lf 15637815463) (lf 15637815463)) (node (lf 117111478853765) (lf 140747554906134) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257865) (lf 107763145932836) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293082253) (lf 810737553593761820) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221903) (lf 100067638165556) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407054918) (lf 13959913552) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443416757) (lf 135253084520516) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 1008906383028650038) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 7896071250339426730030) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 127552744914956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17249067201)) (node (node (lf 1286299) (lf 7379508356586416799760) (lf 1286299) (lf 1286299)) (node (lf 1466539) (lf 738675560167014408) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 90170020102166) (lf 140752589668572) (lf 140752589668572)) (lf 3424565))) (node (node (node (lf 13355901063) (lf 3309943) (lf 13355901063) (lf 13355901063)) (node (lf 1044936280432230536) (lf 783712102170083356) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8486466154191170060422) (lf 891802896575283236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 1153029267886997542) (lf 1957999) (lf 1957999))) (node (node (lf 79174434898054) (lf 13087703092) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362477613) (lf 12885524544) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395921) (lf 1071986464089030764) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310421719) (lf 135253889826896) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136348821) (lf 1008923977362178134) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 7896071253637961613364) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1107963581577822222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3547567)) (node (node (lf 18143888220177) (lf 1143993478645645328) (lf 18143888220177) (lf 18143888220177)) (node (lf 12685058205) (lf 792718755963994124) (lf 12685058205) (lf 12685058205)) (node (lf 1892547) (lf 792723697592205344) (lf 1892547) (lf 1892547)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738221944865) (lf 792718756098211854) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676933) (lf 936845484885409824) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 783715955024183312) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 900805692481929244) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 891809493645049904) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315726417) (lf 1153035865627951152) (lf 7315726417) (lf 7315726417))) (node (node (lf 44532435656713) (lf 15033720928) (lf 44532435656713) (lf 44532435656713)) (node (lf 12282388627) (lf 8264925065921484406828) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1153030365385375752) (lf 46734814781461) (lf 46734814781461)) (lf 140753999036600)) (node (node (lf 963853893275631750) (lf 8264843985735028801552) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288703129) (lf 7896107289032050409536) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843421) (lf 738671705165398036) (lf 1843421) (lf 1843421)) (lf 3473693))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 7896071238244798824472) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 1044920335634071572) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1071971067906097184) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 864780748853870616) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060943) (lf 117659287601196) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 1044942876092203076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1675403390463279156) (lf 127555697705016) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 954857684640301100) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 891789696731185164) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718)) (node (node (lf 10330428900450345598996) (lf 7379472327789397770256) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516123) (lf 9371909876321398472788) (lf 516123) (lf 516123)) (node (lf 1843297) (lf 114359142055956) (lf 1843297) (lf 1843297)) (lf 3391789))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 11879620745) (lf 10469605404) (lf 11879620745) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 96767425511456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908937) (lf 127554355527716) (lf 1908937) (lf 1908937))) (node (node (lf 774698310208405636) (lf 107212853313564) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 116560312827956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448841) (lf 1098992668690514000) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 1153055658179723332) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516071190675) (lf 1008913531800387648) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1008901980485681198) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 675618011578810382) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17248821441)) (node (node (lf 18143888187405) (lf 819734302119346192) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548349) (lf 936833943771676680) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 9076590800270807924758) (lf 942181) (lf 942181)) (lf 3424567))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745468587) (lf 6715425576528734748700) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 1071946881670430756) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735143) (lf 127554489745446) (lf 8523735143) (lf 8523735143))) (node (node (lf 95667109314694) (lf 12885426211) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702701) (lf 139650862661696) (lf 11879702701) (lf 11879702701)) (node (lf 6510223377) (lf 6789068426640514777096) (lf 6510223377) (lf 6510223377)) (node (lf 140204310192311) (lf 1153052360450097232) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822230220957885309074) (lf 83572547584016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953542169) (lf 963869282075770932) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 7674593210272011567118) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 53328528777233) (lf 6346382606463792283672) (lf 53328528777233) (lf 53328528777233)) (node (lf 1548445) (lf 891797947766325260) (lf 1548445) (lf 1548445)) (node (lf 1925283) (lf 11006148640) (lf 1925283) (lf 1925283)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 53330676293649) (lf 8264843990133075312664) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228309039) (lf 1062926485121359884) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 828753594659684384) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205143286557491204) (lf 3473791) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 891803996086911014) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144045712696983726) (lf 7674674293757002055728) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143082831881) (lf 13422362691) (lf 18143082831881) (lf 18143082831881)) (node (lf 106114751783057) (lf 139651399532616) (lf 106114751783057) (lf 106114751783057)) (node (lf 123159329702032) (lf 9127067656) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001705) (lf 130857722298476) (lf 17249001705) (lf 17249001705))) (node (node (lf 47830433718291) (lf 684626313297985552) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288719541) (lf 8265105214304626065460) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 108861181181966) (lf 1728667) (lf 1728667)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 774702703892070424) (lf 12148056197) (lf 12148056197)) (node (lf 11806208975238779502624) (lf 10403037198) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892455) (lf 140749299908640) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 900809545336029200) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 1144000075715411996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044945627757707400) (lf 1071953478740197424) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577299093589848621104) (lf 135251742343216) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 97316511015049) (lf 17047249022) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638464533) (lf 7896017206044386557996) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 130851011411976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17248985325)) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 7896161332227578953792) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 1044916484389994516) (lf 1826911) (lf 1826911)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 1008889885857775640) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 792718756635082774) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 16509747232) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 10940022812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957880799342247591950) (lf 105564793733166) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6376005703) (lf 140750642962500) (lf 6376005703) (lf 6376005703)) (node (lf 16443662517) (lf 1153030369411907652) (lf 16443662517) (lf 16443662517))) (node (node (lf 7748434236364146507923) (lf 95668450983982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 8265105209906579554348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 140746883858444) (lf 65426780905495) (lf 65426780905495)) (lf 1153061708850118846)) (node (node (lf 828746454143238280) (lf 7084333429808762830864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564861) (lf 107762542403652) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600452128) (lf 1153056754470141972) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 12416589961) (lf 6641602571436743295004) (lf 12416589961) (lf 12416589961)) (node (lf 127008023060679) (lf 130852286480416) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 17181212708) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 11544059948) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622125) (lf 109963377180726) (lf 35737416622125) (lf 35737416622125)) (node (lf 663625) (lf 16510050422) (lf 663625) (lf 663625)) (node (lf 16577880247) (lf 134153707094086) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339658901) (lf 116561319460940) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322647) (lf 7084369478396991160372) (lf 135802505322647) (lf 135802505322647)) (node (lf 778323) (lf 891790796242812942) (lf 778323) (lf 778323)) (lf 3219847)) (node (node (lf 85837127663780156267462668) (lf 8265006115321614434320) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 140747891343368) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1153035863883120662) (lf 1892581) (lf 1892581)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 1107970729880502284) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 11140382752) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731907719) (lf 734172510832263184) (lf 9731907719) (lf 9731907719)) (node (lf 59926672416781) (lf 9371765730346996776988) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 1062940781927301158) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144045712696983726) (lf 1153022671488221232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509398543) (lf 1597516) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 17046683724) (lf 12953460881) (lf 12953460881)) (node (lf 14430150867) (lf 7674638242969750470664) (lf 14430150867) (lf 14430150867)) (node (lf 17248985273) (lf 135255903092846) (lf 17248985273) (lf 17248985273))) (node (node (lf 10256632912558071889926) (lf 85771570872336) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 1153035863346249742) (lf 6510321749) (lf 6510321749)) (lf 3457297))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194305118384) (lf 738675560972320788) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 13153894432) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 95669054717996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 614411) (lf 891813891691561016) (lf 614411) (lf 614411)) (node (lf 7986913395) (lf 9076870037741356564528) (lf 7986913395) (lf 7986913395))) (node (node (lf 114910844559501) (lf 819749701120606252) (lf 114910844559501) (lf 114910844559501)) (node (lf 93089501971846011145191444) (lf 9371765739143089799212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 1153055654153191432) (lf 117112149942421) (lf 117112149942421)) (lf 140753327849660)) (node (node (lf 18143619768329) (lf 116557896908816) (lf 18143619768329) (lf 18143619768329)) (node (lf 516157) (lf 954873077803089992) (lf 516157) (lf 516157)) (node (lf 778327) (lf 96766955749396) (lf 778327) (lf 778327)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 9371954879332323426328) (lf 11208532105) (lf 11208532105)) (node (lf 97926090784102505085681668) (lf 10403102742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 96768029491236) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 878296495806578716) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524477583) (lf 117659421818926) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449698375) (lf 1062958374113345606) (lf 7449698375) (lf 7449698375)) (node (lf 2007221) (lf 129755526299716) (lf 2007221) (lf 2007221))) (node (node (lf 46731190509587) (lf 864790095440904244) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 9371756733043346669614) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 108861046964236) (lf 135804116164807) (lf 135804116164807)) (lf 17249067233)) (node (node (lf 101165338624136) (lf 9371729694952907980816) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564851) (lf 698134917183275016) (lf 1564851) (lf 1564851)) (node (lf 141302345474257) (lf 10066591766) (lf 141302345474257) (lf 141302345474257)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3162487) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432230564) (lf 8264916049926136627228) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575462789314) (lf 792723704772952100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726061) (lf 1153018272770555942) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387275) (lf 13087653934) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362477615) (lf 123157516910646) (lf 4362477615) (lf 4362477615)) (node (lf 53331750395977) (lf 1071984265065775208) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 1153052359779008582) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136316053) (lf 1008922871206674499) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 9371765743541136310324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1062927584633028622) (lf 680011) (lf 680011)) (lf 3449251)) (node (node (lf 990895282651873428) (lf 8265042144118633463824) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 85221546655756) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 135249997512726) (lf 1876131) (lf 1876131)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 10201169944) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 85221680873486) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 828759092217905184) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 774708755769425936) (lf 9731907717) (lf 9731907717)) (node (lf 90673421238059478307651596) (lf 7896071240443822080028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 140748629696550) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944145) (lf 1153030368069730352) (lf 7449944145) (lf 7449944145))) (node (node (lf 26940249612301) (lf 14362632278) (lf 26940249612301) (lf 26940249612301)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 107761266884616) (lf 14430134419) (lf 14430134419)) (node (lf 1153056760913526968) (lf 1153052362060709992) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 118207768879239) (lf 7084252365015470014480) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515703) (lf 9371909859828724056118) (lf 1515703) (lf 1515703)) (node (lf 6241820701) (lf 1153049057485979662) (lf 6241820701) (lf 6241820701)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 819738700165857304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231119024) (lf 891797948303196180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986798663) (lf 1062958370958917664) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 774708756306296856) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 109962706092076) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 891820488761327684) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880243) (lf 108863999754296) (lf 16577880243) (lf 16577880243))) (node (node (lf 936845489248256140) (lf 94568939356204) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702591025317) (lf 9371810775139363586092) (lf 134702591025317) (lf 134702591025317)) (node (lf 990909030104334484) (lf 738667307118886924) (lf 990909030104334484) (lf 990909030104334484)) (lf 14093884496544902529086)) (node (node (lf 31338296188949) (lf 6420241635954756255760) (lf 31338296188949) (lf 31338296188949)) (node (lf 1007677) (lf 1008923970718318668) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 107762072190996) (lf 17114603743) (lf 17114603743)) (lf 3260711))) (node (node (node (lf 1006706695) (lf 3260771) (lf 1006706695) (lf 1006706695)) (node (lf 12416508041) (lf 100066027552796) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276696404162) (lf 140747555692566) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908967) (lf 1153029267752779812) (lf 1908967) (lf 1908967))) (node (node (lf 95118293049477) (lf 819744752848519196) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 105565196386356) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182422974478) (lf 1044949473161969744) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 16443547829) (lf 17181474884) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004465157) (lf 1008913531129298998) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 8265006131814288850990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 129751768203276) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304358772929)) (node (node (lf 1269907) (lf 7822230214356251344912) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 792718755695558664) (lf 1466523) (lf 1466523)) (node (lf 140752589668560) (lf 6494001593950499291158) (lf 140752589668560) (lf 140752589668560)) (lf 3506485))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432214152) (lf 7822203199355556839452) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035945575395639430) (lf 11007123492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1040495) (lf 108862791794726) (lf 1040495) (lf 1040495))) (node (node (lf 783705509597364358) (lf 12215148598) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288702993) (lf 116561118134336) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 1099008061853302892) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421687) (lf 17181573200) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136283269) (lf 1144037461594194016) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 9371810779537410097204) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 90169483231246) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 35736342732825) (lf 9371900831738748370960) (lf 35736342732825) (lf 35736342732825)) (node (lf 1548469) (lf 792710508485935116) (lf 1548469) (lf 1548469)) (node (lf 1892515) (lf 828752495148040224) (lf 1892515) (lf 1892515)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1597575) (lf 1597575)) (node (lf 10773348927598900822020) (lf 139648178307096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35737953509409) (lf 828747553117241358) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676901) (lf 11811553312) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004101) (lf 878297594512916496) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 7896107269240841109532) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 936845489918836784) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726385) (lf 127555160834096) (lf 7315726385) (lf 7315726385))) (node (node (lf 44533509398537) (lf 15033172035) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 9371729710346070769708) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 114358336749576) (lf 64327135158293) (lf 64327135158293)) (lf 140753864818872)) (node (node (lf 963870386017198226) (lf 9371648630159615164432) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526453) (lf 954868679756578880) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 747678904554356756) (lf 15101304989) (lf 15101304989)) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 8265006119719660945432) (lf 11745419399) (lf 11745419399)) (node (lf 614467) (lf 1062934734143586324) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 140751447654432) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 954852741401444376) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 123156845821996) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 1062957274601717828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1675403390463148084) (lf 129754720993336) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 963864884029259820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653250196) (lf 936825693675978764) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304358953199)) (node (node (lf 10330428900450345598984) (lf 774698305845559312) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1007679) (lf 9371954912317672259668) (lf 1007679) (lf 1007679)) (node (lf 53332555735073) (lf 127553281785876) (lf 53332555735073) (lf 53332555735073)) (lf 3440941))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 15637815461) (lf 116558702215196) (lf 15637815461) (lf 15637815461)) (node (lf 1026937276495052932) (lf 107762541953056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 129753378816036) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479523466) (lf 954852741669879836) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959783715651726) (lf 117659824472116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 15570526312) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390070) (lf 114362497499206) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 117108257235091) (lf 109956263641123) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 8265096203806836424750) (lf 135802102669491) (lf 135802102669491)) (node (lf 778333) (lf 738668406630514702) (lf 778333) (lf 778333)) (lf 17248821441)) (node (node (lf 85835946946058649289785356) (lf 7822239221555506102288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575925) (lf 10402988040) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 101165136543766) (lf 942183) (lf 942183)) (lf 3506487))) (node (node (node (lf 40133315338247) (lf 3359103) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234443) (lf 7084360458003596869660) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 1098968477287219236) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735087) (lf 129753513033766) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 13422395464) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 81372987424776) (lf 123709085524113) (lf 123709085524113)) (node (lf 9372058511608756486326) (lf 129757942218856) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822230218758660702340) (lf 6346364587667236257808) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937331252) (lf 1008905279020564532) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 8781442890692871716878) (lf 1827027) (lf 1827027)) (lf 3326217)) (node (node (lf 53330676293661) (lf 6715317487938654404632) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564735) (lf 936833944040112140) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1071946878649925664) (lf 1990851) (lf 1990851)) (lf 3195205))))) (node (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 10625756967207516176400) (lf 9371648634557661675544) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 8523341879) (lf 1062934733606715404) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 882796790993436704) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143287027277830) (lf 3506559) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 936839992360697894) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877742) (lf 101166881374256) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26939175854089) (lf 13423370312) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 14227767372) (lf 12953460909) (lf 12953460909)) (node (lf 123159329702032) (lf 140746615422984) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001657) (lf 134156257230956) (lf 17249001657) (lf 17249001657))) (node (node (lf 47830433718279) (lf 7822104113566684741648) (lf 47830433718279) (lf 47830433718279)) (node (lf 12416639157) (lf 9371909858729212428340) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 114358739402766) (lf 1663131) (lf 1663131)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 7895981166252251250712) (lf 15369412773) (lf 15369412773)) (node (lf 11806208975238511067168) (lf 1044920335231418382) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449944167) (lf 936849882931986464) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 107212048007184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707655931444491223180) (lf 8265096193911231774748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 1107982275759226928) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1657385143260282928) (lf 17181311024) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114908697059465) (lf 783720904101576748) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308434414017740820) (lf 135249057988616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140753864851676)) (node (node (lf 18143619768341) (lf 105562780467216) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581241) (lf 8265105220901695832128) (lf 1581241) (lf 1581241)) (node (lf 6510338135) (lf 1098959680723746836) (lf 6510338135) (lf 6510338135)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 1143997876692156440) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 882790749182656534) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 2097184) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 10469531676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 109962840309806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747527) (lf 936857584546742342) (lf 7449747527) (lf 7449747527)) (node (lf 16443662517) (lf 114362363281476) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 107214061273134) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 90169349013516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1153061708849987774)) (node (node (lf 84122707067016) (lf 7379481334988652527632) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548467) (lf 114359612170320) (lf 1548467) (lf 1548467)) (node (lf 1585320401457250336) (lf 747680004065984534) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 15637815433) (lf 7379472334386467536924) (lf 15637815433) (lf 15637815433)) (node (lf 118210990497927) (lf 134150821412896) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742797) (lf 6789194543922755797030) (lf 7315742797) (lf 7315742797))) (node (node (lf 3154239499) (lf 13087637548) (lf 3154239499) (lf 3154239499)) (node (lf 26941189365777) (lf 12214435894) (lf 26941189365777) (lf 26941189365777)) (node (lf 794705) (lf 2097307) (lf 794705) (lf 794705)) (node (lf 17114783975) (lf 135253218738246) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525703317) (lf 123156241842252) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 819754093328646196) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 936826793187606542) (lf 778315) (lf 778315)) (lf 3285391)) (node (node (lf 103914386137229) (lf 9371810759746200797200) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 698136016963354636) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 127553416003606) (lf 1925349) (lf 1925349)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 140747891376140) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 1044926379994693664) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778631) (lf 10939924496) (lf 10268778631) (lf 10268778631)) (node (lf 59926403915789) (lf 7379562406379015110684) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 1071947981182058534) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976937) (lf 107763951239216) (lf 7449976937) (lf 7449976937))) (node (node (lf 18143082815497) (lf 14228414548) (lf 18143082815497) (lf 18143082815497)) (node (lf 864788446912544912) (lf 117661971955796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309199059) (lf 96766150443016) (lf 16309199059) (lf 16309199059)) (node (lf 16443580601) (lf 17181818990) (lf 16443580601) (lf 16443580601))) (node (node (lf 100615582834835) (lf 6346382602065745772560) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 954863182198439990) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 127552879132686) (lf 6510321741) (lf 6510321741)) (lf 3293463))) (node (node (node (lf 1409359877) (lf 3408215) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 810731500911099928) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445602264933595545776) (lf 747682760227078164) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986864231) (lf 1071964470836232224) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 10939990040) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 128656485138570) (lf 936849887965347896) (lf 128656485138570) (lf 128656485138570)) (node (lf 7986896979) (lf 1153052358302613552) (lf 7986896979) (lf 7986896979))) (node (node (lf 114910844559497) (lf 864785697394393132) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025198314593337364) (lf 864785691555921964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 639588115048153100) (lf 121510330671253) (lf 121510330671253)) (lf 134156258083004)) (node (node (lf 31338296188951) (lf 117657408552976) (lf 31338296188951) (lf 31338296188951)) (node (lf 499763) (lf 1144024264971223112) (lf 499763) (lf 499763)) (node (lf 8523604055) (lf 101165002326036) (lf 8523604055) (lf 8523604055)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 94568469331996) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 1044920335768289302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1153018272636338212) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 783715955829489692) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221927) (lf 123156980039726) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862215) (lf 1071965573368102982) (lf 7449862215) (lf 7449862215)) (node (lf 16443547861) (lf 130855037943876) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004497941) (lf 954862087988478004) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 8264961095818015064110) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 8781587004781436207116) (lf 135804653068487) (lf 135804653068487)) (lf 17249067201)) (node (node (lf 1269787) (lf 6715425569931664982032) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 698136016694919176) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 1071939182068498454) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881714614408) (lf 9371720694350722990108) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 963880284776317062) (lf 828752501791981604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676909) (lf 101166210285606) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387271) (lf 12080930868) (lf 96216999387271) (lf 96216999387271)) (node (lf 3288719377) (lf 139650191573046) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 1099005862830047336) (lf 5436448841) (lf 5436448841)) (node (lf 16577781943) (lf 127557308317776) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 1008922877850550356) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 7379562419573154644020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 1071934784021987342) (lf 679963) (lf 679963)) (lf 3482023)) (node (node (lf 990895282651873420) (lf 954842291477512208) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581245) (lf 738675560435449868) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 17181098006) (lf 1925351) (lf 1925351)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 116558433779736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1144019871287656622) (lf 738675560569667598) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15638241445) (lf 882802288551657504) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 774698305241579536) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421238059478307602444) (lf 8265006121918684200988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147913) (lf 828759096714264624) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944113) (lf 114361021104176) (lf 7449944113) (lf 7449944113))) (node (node (lf 44533509398541) (lf 14362001475) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 1153029265873731592) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999134904) (lf 1153052362329145452) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 118209782161559) (lf 7379400270195359711248) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 9371954895824997842998) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 6789077440436839301140) (lf 6241755165) (lf 6241755165)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 9371765728147973521432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 936833944576983060) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798631) (lf 13959299104) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 810737553325326360) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189316623) (lf 11543347244) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 936856485035114564) (lf 59928820162573) (lf 59928820162573)) (node (lf 1108019665060905138) (lf 114361557975096) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 936845489248256136) (lf 107213927055404) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702591025301) (lf 900814488574951468) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364884) (lf 792710503452639244) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544902398014)) (node (node (lf 31337759285257) (lf 6641602564839673528336) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 1144031961552699468) (lf 516147) (lf 516147)) (node (lf 17114587351) (lf 108861583835156) (lf 17114587351) (lf 17114587351)) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 15637880999) (lf 105563585773596) (lf 15637880999) (lf 15637880999)) (node (lf 954873085387358340) (lf 90170355646496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241481) (lf 108862657576996) (lf 15638241481) (lf 15638241481))) (node (node (lf 6346382602072256233604) (lf 819740898585133084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7010555477762724118670) (lf 109963242962996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879407054862) (lf 1062963871671484496) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443416757) (lf 1153049061109858372) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 963875879145439267) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 9371810776238875213870) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 130851279847436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105569)) (node (node (lf 1269899) (lf 9371756716550672252944) (lf 1269899) (lf 1269899)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 140752589652176) (lf 6789194535126662774806) (lf 140752589652176) (lf 140752589652176)) (lf 3522869))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 8264925057125391384604) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1044925283906158628) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 114360350015526) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667176464522) (lf 12214362166) (lf 95667176464522) (lf 95667176464522)) (node (lf 4362477585) (lf 117660629778496) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 1108016360619688046) (lf 6510223433) (lf 6510223433)) (node (lf 140204310323415) (lf 1153049061915164752) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6641530511650192507012) (lf 1144037463741677664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 900818886621462580) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 8781388847497343172622) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 53328528777241) (lf 9371954874934276915216) (lf 53328528777241) (lf 53328528777241)) (node (lf 12684992669) (lf 828747552983023628) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 891802890870751264) (lf 1990891) (lf 1990891)) (lf 3506497)))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 6641602569237720039448) (lf 12148121765) (lf 12148121765)) (node (lf 96716463925156082222497824) (lf 882790748645785614) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443547845) (lf 1071953475719790624) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 810737552788455440) (lf 10268844169) (lf 10268844169)) (node (lf 130304007577741) (lf 954848888547278876) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 11812429872) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315529777) (lf 129754184122416) (lf 7315529777) (lf 7315529777))) (node (node (lf 82209907429036952849072140) (lf 15033983072) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8929043885775664726162) (lf 7084360466799689891884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1153035862943596552) (lf 64327135043605) (lf 64327135043605)) (lf 1040507)) (node (node (lf 7896026202252887867526) (lf 94567664025616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 963875879145537600) (lf 12416622745) (lf 12416622745)) (node (lf 1810645) (lf 792714901499150356) (lf 1810645) (lf 1810645)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 9371810764144247308312) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 1071941933398343700) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 15570108448) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 1008895936929988632) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 139649520484396) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 1071964473856475204) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13724904574675183108148) (lf 130854232637496) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1008900880974053420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 9395503116) (lf 1761367) (lf 1761367)) (lf 141304358953183)) (node (node (lf 10330428900450345582600) (lf 8264916043329066860560) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 417835) (lf 9371954913417183887446) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 129752305074196) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457325))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (node (lf 12416491657) (lf 117658213859356) (lf 12416491657) (lf 12416491657)) (node (lf 1630279) (lf 108862053597216) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 130852890460196) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 1008895937198424092) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 123157382692916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663629) (lf 15838961772) (lf 663629) (lf 663629)) (node (lf 13798700558169410289718) (lf 127556637229126) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516339626131) (lf 109964249628744) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802505339063) (lf 9371900848231422787630) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 747675606019473422) (lf 761939) (lf 761939)) (lf 3162371)) (node (node (lf 85837127537679366701088780) (lf 9371765723749927010320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362575917) (lf 1044920334828765192) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 107762206408726) (lf 843843) (lf 843843)) (lf 3178809))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772000427) (lf 7896017197248293535772) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 140748495478820) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773485231) (lf 134151559610406) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9346855575561) (lf 12885450816) (lf 9346855575561) (lf 9346855575561)) (node (lf 97318524526737) (lf 116561655005256) (lf 97318524526737) (lf 97318524526737)) (node (lf 15034097864) (lf 6789077433839769534472) (lf 15034097864) (lf 15034097864)) (node (lf 17249001717) (lf 130857453863016) (lf 17249001717) (lf 17249001717))) (node (node (lf 7822230220957683957892) (lf 6641512492847125954576) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405154423445291032) (lf 1144013269854945332) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827019) (lf 1153018271159943182) (lf 1827019) (lf 1827019)) (lf 3490059)) (node (node (lf 35736342700049) (lf 7084252369413516525592) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592311) (lf 936825696562053132) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1098968476816801824) (lf 1990819) (lf 1990819)) (lf 3227973))))) (node (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 1071941932861472780) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 891803990382395424) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143287027277828) (lf 3539327) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 26941055082509) (lf 819740899189112860) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 11141341222) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017663150) (lf 9002839867066505691184) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 44531361898505) (lf 1335372) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 14362001484) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1153011673687425032) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 135255768875116) (lf 16577798329) (lf 16577798329))) (node (node (lf 47832447000599) (lf 8264825971336519286800) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 9371954894725486215220) (lf 101717107974297) (lf 101717107974297)) (node (lf 999920077649821850) (lf 8781587005880947834894) (lf 999920077649821850) (lf 999920077649821850)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 9371720692151699734552) (lf 15369281669) (lf 15369281669)) (node (lf 11806208974138999439392) (lf 1062934733740933134) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 7986815079) (lf 12348489760) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 1008895936393117712) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 9371909845535072895004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249731208) (lf 140749300785200) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657385142991847472) (lf 1153049059767681072) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114910844559503) (lf 878297596391964716) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864341) (lf 9371756731943835041836) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 17180983304) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140753864851644)) (node (node (lf 13745439023113) (lf 109960827043856) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 9371909865326282195008) (lf 12953526425) (lf 12953526425)) (node (lf 794719) (lf 1107966880112705556) (lf 794719) (lf 794719)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 8265105198911463276568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 891797948437413910) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 140753461166112) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 13087506460) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122137102) (lf 11677564974) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436399631) (lf 13288824902) (lf 5436399631) (lf 5436399631)) (node (lf 2007269) (lf 1153035866970128452) (lf 2007269) (lf 2007269))) (node (node (lf 15944596496403) (lf 1008913530592428078) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 9371954890327439704108) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 7674638245168773726220) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1153061708313116862)) (node (node (lf 101165338640532) (lf 783705505100316688) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548459) (lf 129752774959212) (lf 1548459) (lf 1548459)) (node (lf 1585320401323032608) (lf 792716001010778134) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522863))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 15637880969) (lf 774704902915325980) (lf 15637880969) (lf 15637880969)) (node (lf 127007083520135) (lf 17180876832) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693645) (lf 96768163708966) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154239495) (lf 11678277678) (lf 3154239495) (lf 3154239495)) (node (lf 3288719405) (lf 116560447045686) (lf 3288719405) (lf 3288719405)) (node (lf 6510223377) (lf 2097275) (lf 6510223377) (lf 6510223377)) (node (lf 17114783959) (lf 17181491270) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516071190661) (lf 123151745384515) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 7822239241346715402292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 9529720846) (lf 1007711) (lf 1007711)) (lf 3326211)) (node (node (lf 846763051944411276) (lf 900799095412162576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 698139315498287116) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 129752439291926) (lf 1990885) (lf 1990885)) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 698139315632504846) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1071947978161569824) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 9664225296) (lf 110511187370119) (lf 110511187370119)) (node (lf 90671650296583557193433100) (lf 864776895462899740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 1098969578946330662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976913) (lf 1153029268558086192) (lf 7449976913) (lf 7449976913))) (node (node (lf 26939175837705) (lf 14227767363) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1153018270757289992) (lf 14295916691) (lf 14295916691)) (node (lf 17248886969) (lf 17181868148) (lf 17248886969) (lf 17248886969))) (node (node (lf 118207768879251) (lf 6641530507245635469328) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 1008906378532192310) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 129751902421006) (lf 6510321693) (lf 6510321693)) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 9371756720948718764056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 792718756500865044) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 13288128544) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 10201096216) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 100067101294636) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 12349300792) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 1153056756349190192) (lf 16577896691) (lf 16577896691))) (node (node (lf 792713258540826760) (lf 900814494413422636) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 134702322573461) (lf 7896071249239915102252) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 666609712812425228) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 31337759301641) (lf 123154966773776) (lf 31337759301641) (lf 31337759301641)) (node (lf 499755) (lf 9371900862525073948744) (lf 499755) (lf 499755)) (node (lf 1040479) (lf 8781478922788425629716) (lf 1040479) (lf 1040479)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 11879637129) (lf 95667980976156) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 1071941933532561430) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760200) (lf 101166076067876) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743109) (lf 878297595318222876) (lf 95117487743109) (lf 95117487743109)) (node (lf 131404458762415) (lf 139649654702126) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449665551) (lf 1107994370387132486) (lf 7449665551) (lf 7449665551)) (node (lf 16443547829) (lf 134153572876356) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190542357) (lf 864791194952532022) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258023) (lf 9371765740242601426990) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1153035863212032012) (lf 135804116066455) (lf 135804116066455)) (lf 17249067233)) (node (node (lf 237595) (lf 7084360451406527102992) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 85221278220296) (lf 1564827) (lf 1564827)) (node (lf 123709958095056) (lf 140747554947094) (lf 123709958095056) (lf 123709958095056)) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279761125512) (lf 6641611578635998052380) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035937878814244998) (lf 882795697320525860) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307833233580) (lf 107763280150566) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 783705509597364358) (lf 12080144436) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416605713) (lf 109964048269376) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510223437) (lf 1108013062084804712) (lf 6510223437) (lf 6510223437)) (node (lf 16577650871) (lf 134154378182736) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670533) (lf 1144030866671910996) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 864790089602433076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 1098956382188863502) (lf 614427) (lf 614427)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 1008885487811264528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 747682759690207244) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 747687700647411744) (lf 1990887) (lf 1990887)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608674) (lf 117657945423896) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1581121) (lf 747682759824424974) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 891809487940616224) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778629) (lf 878296495001272336) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125925) (lf 9371810766343270563868) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 882802294390292528) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449747505) (lf 8781587024572645507120) (lf 7449747505) (lf 7449747505))) (node (node (lf 26940249612297) (lf 14362894422) (lf 26940249612297) (lf 26940249612297)) (node (lf 16308936883) (lf 139653010145376) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 108860778528776) (lf 1744981) (lf 1744981)) (lf 135256306679992)) (node (node (lf 819738705199775878) (lf 7822122127965194256400) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526453) (lf 7822320312737077985344) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 82473304375316) (lf 15101305045) (lf 15101305045)) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 864774696439644184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 10403086356) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1044949469739221024) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932939) (lf 819744752580083736) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060967) (lf 116559775957036) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 13154607172) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1153035866164822072) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248239752) (lf 963864889196724268) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 134702322458773) (lf 7896107278036934131756) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098995421161226388) (lf 828739301008474124) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884496544365527102)) (node (node (lf 31338296188937) (lf 7084324422609508073488) (lf 31338296188937) (lf 31338296188937)) (node (lf 516139) (lf 1144037459110920268) (lf 516139) (lf 516139)) (node (lf 139653010940118) (lf 8781541973183208931348) (lf 139653010940118) (lf 139653010940118)) (lf 3375405))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 109961632350236) (lf 15637733513) (lf 15637733513)) (node (lf 1026930679425286276) (lf 91269867290656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908965) (lf 114360215797796) (lf 1908965) (lf 1908965))) (node (node (lf 702640716170477700) (lf 864780749122306076) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959783715651750) (lf 12080218164) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 1071971070926241872) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1153052359644790852) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 1008911880586788928) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 9371846805035894243374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 17181016076) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105537)) (node (node (lf 1286173) (lf 7084369458605781860368) (lf 1286173) (lf 1286173)) (node (lf 855787295240175770) (lf 891797947497889800) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 843877) (lf 96767089967126) (lf 843877) (lf 843877)) (lf 3359031))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 9371729701549977747484) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 1062939682415673380) (lf 44535120453701) (lf 44535120453701)) (node (lf 909359) (lf 1153035864956862502) (lf 909359) (lf 909359))) (node (node (lf 95667176464518) (lf 13087719478) (lf 95667176464518) (lf 95667176464518)) (node (lf 11215908654132681342992) (lf 123158187999296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436416017) (lf 7674476113383164837896) (lf 5436416017) (lf 5436416017)) (node (lf 140204310323383) (lf 1153051260938453072) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822122132367603810436) (lf 5756068777307456864272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 9371846808334429126708) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 1153011674090078222) (lf 1810635) (lf 1810635)) (lf 3227913)) (node (node (lf 35736342732817) (lf 85772107743256) (lf 35736342732817) (lf 35736342732817)) (node (lf 1548461) (lf 882790748511567884) (lf 1548461) (lf 1548461)) (node (lf 1925315) (lf 936838887815544864) (lf 1925315) (lf 1925315)) (lf 3522881)))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 6715389545532692463640) (lf 11611185285) (lf 11611185285)) (node (lf 11806208975238779568176) (lf 891797947900542990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 1098975073886666784) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 819744752043212816) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 963856087936237596) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 1044931880975925296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047094321) (lf 130853695766576) (lf 7047094321) (lf 7047094321))) (node (node (lf 79724190736521) (lf 17046986878) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 810742496027377708) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 127552476479496) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007731)) (node (node (lf 963870386017198214) (lf 95667175669776) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515701) (lf 1008911876090331200) (lf 1515701) (lf 1515701)) (node (lf 14832803997) (lf 828743699054985236) (lf 14832803997) (lf 14832803997)) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 15503646887) (lf 954846689524023320) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 1107970730417373204) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 15838576672) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932933) (lf 1008913529116033048) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1098986071620747332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1675403389523623988) (lf 17181376568) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 14161191059) (lf 900815593925050414) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7896161321232462676012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 1071933684510359564) (lf 65426781003847) (lf 65426781003847)) (lf 141304358887615)) (node (node (lf 84122774184073) (lf 9371720687753653223440) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007659) (lf 90170356359204) (lf 1007659) (lf 1007659)) (node (lf 12986944728738600452128) (lf 130851816718356) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506477))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 15637880997) (lf 123155772080156) (lf 15637880997) (lf 15637880997)) (node (lf 5839069255) (lf 114359611818016) (lf 5839069255) (lf 5839069255)) (node (lf 16040943819) (lf 134151425392676) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 1008913529384468508) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 139650057355316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 15973179502) (lf 5436448785) (lf 5436448785)) (node (lf 17114783987) (lf 129755660517446) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283283) (lf 1008916280780783688) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 9371909855430677545006) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 792711602964267022) (lf 761931) (lf 761931)) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 864770298393133072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575901) (lf 1062934733338279944) (lf 4362575901) (lf 4362575901)) (node (lf 942147) (lf 108861718052886) (lf 942147) (lf 942147)) (lf 3211577))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745452171) (lf 8264952078723155656732) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 792724804284579878) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773452463) (lf 135251071254566) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143082831885) (lf 13087801408) (lf 18143082831885) (lf 18143082831885)) (node (lf 12953460911) (lf 117661166649416) (lf 12953460911) (lf 12953460911)) (node (lf 14027391120) (lf 82472499068936) (lf 14027391120) (lf 14027391120)) (node (lf 16577896681) (lf 135255500439656) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957885309060) (lf 6715299469142098378768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405158271937331224) (lf 8265096207105371308084) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1826971) (lf 7674674275065304383502) (lf 1826971) (lf 1826971)) (lf 3522827)) (node (node (lf 53328528744465) (lf 702645109854011416) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362592303) (lf 10403020812) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 140748494503968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p29001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf27e8c0ab01b13f3e43c887e848f083432482469f9b1d6c2e944c1881613027e5c3051f8f0e9421945d58ec63f1a2e9c5d50ae6174a3f5c88707821fe43f54fc986ae22043ecc8730fb13f1e50c81f114bd3f167e28fc70406283a7e3ca191f8b07fc0fe8af683db07440f64fc3874a10aa7e0cfc103fa07dc4fb4fc1941e07c452a44358ec610d27dfc0ab01ad3ef60ea81d101ad219e43b88669f7702ac0784fb98e761a027dbc20f04f6009a7dac349046d3ece205842a9f6300642ff486990ba21a27d7c31307ad3e961e483d505413dce02681769ecb083432285fe9c6f1a243b94e1781021e8e3d18e0d90ee1dd23e5c86d0f95208e43988229c0f0ffc20f444d886e1132401c875100537de10382189a8f018c0524119821a046408b8d469b2b06c40d581b71b2937d616a86849b8b08ec3424d71886e1804241844c9ad70df43d6c7ad10ea1f726b4c6d50e51358e09d817681bf12a42c684ba81b7036c00680de9ab335642e04d618b6a1be43a24d5b8b8635662118a3b909621343fa4857881a16cc3a987450c820fb42cc872b0cb605fa3b4c5b30ed1130613c82fb05b512f625e855f09811f862c585bc8f231674364872c8ed31d4c3b2c40d0e8d1d8e0ff81f913ed10d621a8a0303ee28ea21ac1f103fa2a520bfc7290e561abc30b85fe82f305e4007817e886710d41e184328ec3013422a465f803a005c078462580121d8c3b044738cbe12b207bc07101ed0dfe2e1873706cb3cbc42142cb85f63d92124c8730f2103de220854f0c8e11ca03cc61308a5001602b805900a603ec086810f000a358c70b8e0700a201e203dc60304310016087810d01f6015402b805300a200146ac8dc51b8e01e616580f6800b043c086811101f6015c0298051000a01e470c8d65049203da03cc005021e043403d80fb00ae014c02880790492382c028864b04a23e1c07b83651ad235b46b886271f2a1a14245865b1ac23dcc6b54249849235741688e0e84930b341658d6c80f3357c7008e1d05a603da002cdf5021e0434088807900f603ec02b805300a2001400087691c32359470482cb04a23e1c71b835f049218947128df70c06193c42a88570ec61d943d187e104320dfc142841706191da608680fb00ae014c0288fa50ed238346ad825101ee35a2706c85b1c19356e16582511ad11da67d2810d00f603ec02b805300a2356c3b480f71ab91da607d80510c9603dc3b44d5b9f4a043403d805700a6382c165864b00a21da67ca848b1ac21da41248d5a9f5b0e5438c4fab88221d0a7d4c31b07ad3e9e22084910c7a11c2719cf830fbd38c61ee8f269c0b21743f04df59c0a0d14087810d00f6015c02c805300a200140008d631c2e381c165820d048e178c2f686230c7e09247188df50c06193c42a87630f460864142828d0cde38ca702ce0500ae04347054e05868a043c086811100a601447c38e051c320b2c6b24e0580a20d147c3864b021e043402b80531f4e38142458f949f4f0d140288f87021a01ec0298fa5059a0b2c12882491ada35a43b48d5a9f4b043c0868e1a9f4710fc105804f004d3e8624687aa9f3f3e643274f9d84f20a827cdcc290b0d3e667c188549f2f188402784568fff21043ff4f8390ee1e8a42dc4910f5718f47ca47698c4a180400280011f06193c05e885b04321da43d540b183aa02c27b9c4b71ee511b6220846c9f2b11042374f9388823e4a79cc21f004d206679c88189c2b196c3404e059ac238541658e049f27192c2374f91841a091a790c59b1e413e3e13c82f905b53e361fa81ea82b7056c0b4802683d7167c0f54f8b8c8e3e2622084729f0f083432582468ffb1ff43c1c86d0f053e161f684309f0718947b94f7b83a23dea40ac7b70fab21f440a47718ee21f527c0c8770ff53dfe421882b90fa20aa7bec79510891db63b68818906721e43dc482f909a20ca3b5c76b105d1f6e419884d0fb53dbe0e88f6e9ef70fac0f64f798ffe21043d44f6f8b423dba7bbc3a51eeb196438c4f73800e0004300844d0c9e1fec43b88549ee307540784f6f87f207b27b1c2ff1ec53db642f86a49ed709e416b4f698bde17d4340487b8bc61794340485f90f621f442f48638eda218a7b3c71d0b5e19cc3984f6587d210aa7b1c3a308553d861cc8f2a9ebf0f4416f4f5d841e08441eb4f5b84f20a9a793c71d0ce63c9a7acc7f10f2b21e43ca4f57843a0fbc15047cf90f21f3a7aac443088a161a7a9c5090a453d4628485489e9f0bd42114f4d86263d2e13c83ef07ad3d2617882f513713d1e52b8a1115aa3d161f8816308493d0e0fb89a69e8307b40f483f102f53cfe1c881c89e7b05ac0e54f3b8f421a2643a87ac8d0f1a1c2f6868881eb03d400a80f690a3221c20f87f78ee21fda3e3c7710f8d1d7e3af88510bc13cce79987369e7321944414f378722023479ac19103913cce44187c590ca1f123e1c87d0f853cc628585349e5f21f443d4f2d872e3cae1f3842a9e530fbc1514f27880216bc39b8f2588463c8e43d887d0fdd3c861fa81ec9e3f0ffc1ef81cf05c6108c05c87f503c21dbe3b7879a8f13073c05c81e1023a1e5443c87889e3b1394213c5a70b8507ae0e8816503d510960e881ea8757109c1d584249e37073c2c783df03f6077a78cc0a30395171e17586770d4d17162e3855b0b893c5e1bb83fd0849) (q (ReplayFast.packedGroup 6 0x43c70b9088a12f0b4c07c4005810600140005095858a1f143bf50938b661d12304c06d20510af628e86088577029c07442378c0600bc31580530eea1dcc7c1868900f6086c4258f41046e0c441f082bb057a42463f187b70525405e2f79016a11f0c8c10a508d8c160ca403e87a304351ac6358831c905b20b42a2508b80921152844c60320cd1886310804f08b5421e0578472a04300ac02990209ff70dbc7fd50858916402a841c60120fd42063098497201541fe227844d0b22142483ec4bf106b203c41a507b8c16419a2acc6310ab13e860398fa0a0f318c44205073864a41ca83bc0710f5541d6306844c9fd718f47f5506d8c6200ac07e906ca0e7182c10d50158c1a4052838c21b20df38cc1be41078c62015c083906d857e41ae0408e3704693fae2488feaa0d3123422b506780660a1c6fb506580720c8c10d506380ba0d1c11b4787814e1e1a41bc823106d41862b98554a0bf05ac7984143831e050a796c40b1e5941762bd85cea0b712cc4d4449580ce125282cc0611f7540ce1698dd18c8a3e420c5d0331ba104e609c81a903150a661c6842a85070a6432e8282a0af170482ac7e51089414e189833885030a042ff50518a5e116a141c0ad0505413e38185d2a09b1b44298504b8c7240123fec605014e00d414580c50ffa1132824cf690df5411e2cc8724a08b1e5478d50438fd21e4a820c6431f1140fe2cb85328d5f196c357415f82be050a6b8c0351ae11826304844ea07b2bfc0c38ae2a07708045805039808640de3098456a06b0fac21250338a863982818c2f11e4d40be033846ca03f31c42c35015896611327fcc063033121964328e569fe7016c80f4f418c5608d26b8c4b31ae13c7e30c84569c2b103c1b44d75818e009a43ec75b086521e631c8e1490ef166c1f881ec90eb1d3c2e948738b3607a2437c4c7098a35d2436c57b0a69219672a84771ca12176384843290af163c2e0478780b61e1a429c1d11e811e261f28788909b07dc78f484b80a6407a420c05720011abe21f86ae907f017c7fc483d88723fca41dc05f202901ee103807a833f06dc0cf47f990ae1da206fc4db01bd077e0e781de842f081c10b4215840e085210dc207043507860e781e083c7073c0f141db839e076a0eec1cf03b9112e21b844a8467082411944618872118211ac20904691cce38e87328e731c7439c47358e3a1cd2398c71d0e611cde38e873681531fe4054479d8ff21e723f3c84d0fcd1d76426875c904f2134425481b909a209a408c84d10351fb642688108ecf1fb43b3477b8fda1dea403c841100d1e36420878c901f2194407478b90ca1e2a3e8c8730fa11f9643c87e48efb21e43be480b90f2202a3f4c87d0fd11f5e43e87d690732174437479f90da1e7a3c0c8770f01002643a80088bc3214c2f04571907e15c241bc8390ae120d641d85708fd320d42b847e7907a15c23f2c8370ae10f063f483c08eff1f9c1e0477d8fca0f02054c77f01511d763be80a880131d7400447678ece0022808c1d12021400e02f90029fd711047f542198c0e08627eec5b31fb911ce22184728ec310fc3b042cb88160b2a03cc43f00f13c860e88f208287074c0a14283841e0a0a256c4430959079e0e881e683d307440f441ef83a207ba117c20b045d115621f845488b710fc22d4471888211c218ec21106391456222851488af10fc22b4453887e114a2a7c6470a9d35862088d609f0f01cc7c34f97887e3e5a155c3d1079a0da2152c2a5078e0aaa816c0671f1140ae03390298c863e52813c61920153d362078f4c8f371e6c1e0884d0fd10dfe2d4837ea04b2114410c8791041408e106826e8a5b3d6420e435d8a5a0d72227c437089d08de1048236a04303f404045598412156280fc62b2001407642285bc9f73196c7dc454b8a9a152a80dc63d08ea3e522a7c44100e2153c238446f8c7a1104033846e8f0b21d43c247e390fa1f8c1e042c985920f5a800c209200140663078084a02f17d43425015868e400a809c65901491256220863d092a11ba29dc6ef06d914de29b85750a75116621f8458a023167c0f4500f8bca1a12806c3c705a9402e21f804908ad021e1048086a01317c42f980269ff310e41a88ff320063fe440350078882183c024848d08ad152e2a585869f6b06540e4486b8dbe17fa31ac87510d5021e31a8fb4810b196c3374001810a000404350058cb61a12706c28107ad1fee70687faa007082431b8236a0030ad411a4fff855a03e27fec2d101e93fee42c864e9ff321043da4ff7853a03622acc2b70469155e2ab857b0ab13e4e0398f929feb142c2aa46af8d5e18742ff4fed86a23fb27f9c6330a8611823bcc08306df21043bc436d86da0f2c1b74fed84123fb23c3c209056a08d407487b110da1e1a7f8c00f0016065a7f7c00b03313fb6315805d046d11ae220846a9fd701b423743438dce1ba40cd4173844605cc19fc343078a0cfa7f4c1650b3e14d27f3c5731fcb10443a24fe39c4e067e0da8da08337067c00b819a9f571ba47d54fe19b42389c0d48dca9fbf04ec0ba4fdd87861d2c3a347bd90ca1ef23e0c7f90f8114ae314864e86bb14ac2c3435b86ba0d6c1eb4fdb881e0d9a7ecc13b03313f5e4058879102d3cce162871d1e653f3e05e8aa08f733f3c3dc4219840e00cc14682189fab04ec0bd4fd382e2) (ReplayFast.packedGroup 6 0x458c39587290cc61adc365914915aa1edc3dd83110fc6208c0e7856d14ae10940a285229037031c57783ed0eae43bc571903b156607d40ff8a57134e168421290d30e52051456286b70d9609dc56a831106ea0cb43e687d30fc6206c2b68522a2db031c577916b87da10343a69169874a10ba7b0c0c715de0fb481d916b14ae07ac50881ff134e0fb48b48f61158945a62ce83ed15660ab48b4516b8b3a40ec55980c715de0fb40fc89a722ca45a686a9167958a1d34581866909de0b9c33a85a921da3db28b2c3ed1ec31d5c86943a3a0762acc8b180c715de202c1d187591602163433484ef22a53d0e1818f608ee309dc1738292874740ec559866910661e5481d8ab322c6031c57783ed22920e8c39485990b4216745808a5715fa07d48618a1107322b521d1d03b1566031c57783ed1066458c8a483a314221dc42cc85a1160207d452b4771a0762acc8b180c715de0fb47a187711601458e05980c11ede295a3b8c6b70f9e20cc0638aef20762acc8a48371074628440fa8a57084a051419a877115a93d0e419879507da1d643348f4314ae03042ca81e322920e8c508814d029e2b546b48afca29310cc21782e1081645241494f438cd21d647b780b31e851dc63b8832d05c20c44218840915c53d0e40586c915fa16442e984d722a5031e81d8ab3018e269c7a1820314ae2c042cd912716060bbc8ae84d7227645862cd86630eaa457e1fc872aa2bb1d542e9515187f207aa878c32d0fa21eea3b8c8330f9e4542063d0f1160207ec3b8903b018e2aca8aac7050aad031e52b809d075207240e5813b02c2059457e80c715fe16942849154818f24144808193004e031c7b7515b904e456627285bca2af051429051558b16295c0d183dd0b420fe47b78f47084a02cc0a28afb05e219a427785bd108a213c41988210fee0a541498523076e0c9420f5153895212fa878c59921e1453e04e81caa29309dc56250f18eaa40ec55985d309ae2bec178866922762c0c86dc5b30ba11dc681d841721e228441008b0121b628442cd83f9229e3dbc2128ab307ba1dc43a58b03080245223b8cafb028a02cc55987290e56198c35b90c90d961b2457f8ad515fa14242c88523104a20a43de877122a30a4c1de832ca29f0de456a914d8eaa435a8a5c617010944ee200867321e716bc7b650dba0760bc4559503ba1b6105c89d90f121e6284488d903aa293107c3f78f2f2239451e1218fdaa27f100439a513ba1b644fc58081fb0406295c4d38307227544fe89f8b03228b16cc3a785990ba144fe86d913f228a0c1c7a15145a28e2c0452b911b2289451e86d81fb0406295c88589a6a27f436c89f8a572276269c1018b01228b1d5487e513fa1b6100438e81fb1602447444285af0b322bec0e7859509521f9c3aa912d21921b2457f850915f944762d7911ca1b72bbc89f8a5721b62c040fa81f91422269c8a1c30921f30e9c89b429988120a6286dd0db160644fc52b8aef07d21d648688ac521da19d457d85950eb2166439486b70e3a073c36590ef21921b2456a8ae315fe2bf41f185ad0a121b640aa873910fe1e5441087e503c612bc293487d874e21f286dd13f14ae2bbc1f4840d21f22c0486d8753061210bc4d381f1074e284287ccaef081a44fc52b83e903f2269c18490f8a27f2bbc2d0913ea283221441384db0b7944fe89e8a1107d242c44d381ff16021d6c1f490b121f915264178548a1ef3db4352856521ee218289ec75707d24454880513ba236034404e913989fa04da89bc7570865032606780c8a26b3cbc88e40c98192009a899c307043a09a2898c6c9225944be3398f6ca25b0fdc3aa912b8b321ca2894c4a90971217e42f86a0a24b166c89251278b661d2c2e851259e42109402280cb02ae009a891c59b0849171e26e85c6a2370fd488d51219e5e1cda88fc79d105144763398736a237166c8585119881a16cc21787010e89445e20683e90e9a10c488acf6f0b420a74395511382c60cf2888c21d221a443e39182a2a21b087419d50d187d20bec868510b81a23dba884c5992191441e25484d4a20b01ac01351038cea3db2880c3a7086543fe3ad90fd89fe174a87dc40d21f31d442184f6d9eda1cda87bc80b097d41263209048a1eb10241c7842aa1e728440fe89a6a1e3295c57781f314211fae38e86d906221faa877c409071e10ba876c407158943ae57790e987da434a873c64708d543962d784a921bd438e33d8736a1c305340ef50df8e6e206426a50dd87a20a8a86dc40d0ea610c286cc1710849435e3658728a18f030486350d58d921ca23f5c7eb0e71434e18190d1881610c2867c59b2069433636c8734a1971d6c85f50c98b621742863c449218642dc25e50c5a16e12ea861c3e10b220304860c15503c542fe2cb85d0a17b0e8c85dc30b086542e6185875b1f8d1f1e3e3881ca16f203c3cc482f905e221285ac4ad0b0d42ce22384b8a16303440f6478f8f2a1e3a857c535215b14c4855c04d1e3d3cae20483831e5542a61c7887ca14f08e416a50a58b363dea851c59b03d94286038846ca13f10241c6842ea13b1834833509b837e3f62837d073064a41ba3aec053020a01f22ddc1b520ca1e8c00044ab8c6e08d220cd067021e385a1e0c13d063908160359032815312ac054875d103a15c41e084d50b7610641025099805e))) (q (q (ReplayFast.packedGroup 6 0x3e6a3bdc4b715690cce0a78a22817f074c0ea8333017e082c3bd8027126e225c14588ca912f0f540e883cf180a33c444b82d719160adc4a280c1119d225e126869519d102fe19983c907aa0a9c0e983cf03aa24c4661893311ca0b5c1068027017e225c465c691180d225e25b8cca817f330c0e888cb180a31dc05d80bf112d239666191cd03aa03e40e981d5194208344724ccb887e1a4465e4cc39986472c6024cc3850e0a2c63b4ca199420ae415a8c8c994316142bf85790b06305c15b8f9a97bf075407c493187920f541538ca112622fc2199c3c907aa0a9c1998ca117e21dec498cc6b051a074c0ea8933096a12dc64d8c97087e009c10685eb17be115a3bdcbf119420f241ea82a703a607440ea820b1f46009c64b8441096e181401a8c99126a236405c88a51262257422680a110022f4c3bd91ce926311e423d8c9f04c22f4a34ecc81056a3072199c33307920f54153893103a6075449b828905162fb4105802719861a745fd4cc3851611045fc81d503a60a245f68fa317ee2fbc661805f0c6e1ed45e5803108f632ea661c5f70be20f541e78df49977075407c8f71055a03ec8354bc79c6e020249bc3c907aa0a9c493493383a607544998935004d12c649b84b509622fda49bcbfb096e32d2472c8e5004d249e0e981d5100f239447180268f6b04947b8433387920f54153893103a615fc1e781d5180a322c1998027041617cc2fc8c77050e201c65d892719962f1c497845f0f6a24dc3d78f832112419c674860b19e61a043738c278e121d125e3cc0507920f541538bc712652f7e24b849904d92f1e0e888c9041602ec44980a104da125c26e8cd4924f3e54247848d04d9201e1e483d5054e322c1058c77180a0a1c0e888c90be642743d089330d1212cc05d8cd511261ed46658f9510b6028413647b583aa18dc02f87b486670f241ea82a71262322c602867103aa10fc2208cbb199600d431b805f066631dc143860d1bee201c3d0433399161104665805f0c6e10fc65d80350bd20754117833319d209845ef810f08f602043b988078d121ed680082351ffe309a199cc8b0882332c02f8637087e32ec01a8bc707aa07340e883cf08f2180419987b50ffe201c227844d1ae211842c884af0a1216ac3f2881709aa038415a82d5119e030449347b580be18dc0ea87b51fe608d434f8c27055a335461dc12501dd0cce21f8cbb0882332c23c864d1916017c01a8bdf04e2043c1988333010230ec67987751f020af2498c1d303aa0834013843f0882330c6028cbb199600d44988c77049609345ef8ce9021e121c8e8c0590c5218047fd8080926310fc65d803503a20a1c49a88cb0176225e44b8ce9087e32ec30680350882332c12b8bdf08f6475244bc8970882332c21f8cbb08f201ec49887a901420dbc5ef91cf80b20202661d1d1051224d466191cf0af20a2449a8cc30792475c6064cc3887e0f242bc84b70d3632e466191d78e121cb28eac0590831474621f91d1051624d425b8c6f049a474e34d8cb8a3a32fb412691cf8d3630028e6c1d303aa249c4928026a3970a245f64d698b3a0fcc6b451ad840646b28e4c0c103c142de26d858d0182078485b86d2a38f083c10682d4a38b163c87051c39ede01148be51c183f608044bb51bf8b521c740e7858f0fc946f619b861e8da716348a946c58d8a1b4c2ff4f3384ee038c79951bb8b4a16a45d351b98eda20c2799c2e5080e19ec79951b78b1e07e48d88f7d0b8146d627385a72367163c0fc91b10b033df42e142958b0215f42aa4291852a0ebc14851b187ca02e40f051af8b522be28d6c1f914a946ae46b81f9114146a624284831a51469e7638d1509123b528d2c59f0eaa1b248d1c3f90e51457e2d0915ea2fb16848be51a187520c048cc519f82c60cfa8cbc3dd05c6465a8cec64d0e2d187e30f822ea33716847a25199847609a216ec6e70b6a1d1216cc2dd079a0b62808c165202145b61f8916ca32f09dc14951958a121fa28c9c23906d9464611c918f85560b5a8c6c1930391185630a822ea3170bc4334913aa3130bc48c3c669230b137489d518388261d1a8c0c59b1e8945fe3aa872aa2fb0fe421251678b32459a8bdc3a722f31d5c2174f6388163d8a88cc75307da166488c8728a2ef0e9c3ad842e958b0e9c562517587da1caa8b9c3e7073210ba8b8c2e704ee19a40608292a2df10343a6842ea2db058c0f3516989de3db23e3c6fb0e310b1616287c709a93d0e2058f42a2cf1d64395516385ce440a8a4c6b3078143b61cd842ea1770e9485d50eb8dd21d1281dc59721913d8625f85650b793d1e202911c958b0fac21743a38f860b12063d03b15660e8c1f28a5707c22b542d080c715de3d1c5808ac515f60e6c1f684330856102c8b34f4787da1d6486b4ac5a0762acc1d183e514ae0f8456a85a1018e2bbc1f68f4703fe2bec4d3830322ce435a40dc61f0c361cb23fcc40d22d115b620582ff08610e8e0638aef07da24144808afb074621fc2b68b010ff21d642cc8b0321de43245718aff0b5a1b6440d90eb21f9206e56290ed0cf61ce22b6d16d16061c747b08afd0b1a031c57783ed0eae43bc5718405103628441d384330ada168452b81f90616269a2b6d03b1566031c57783ed0eae16347b08afd22da2c0c38e90ef15c6101440d8a11074e10bc2058ac504ee) (ReplayFast.packedGroup 6 0x32746658cd317be1a5c6754bdf993a2f340028ccb17ba334c60081d503a611045ef820d004e00a400191d9197231f463a865b0c3647528edc6c10e5131f62428c7ca3b3000c32d81d503a60f541e486191f464742665cbdf00060f541e4860f1996196c12691d0a3af1b0435a51d3996e12146684ccb979a334464e869719bd2f7e5ef80030c1e11040e981d51996196c8e9820b004e475610f866ea3a7000c5ef8ccb0cb6183c1ea83c923a30a843374ccb99962f345ec8c9d0d2e2f828e7c0811c6e1562665cbff17be406c66551cd809a30d28e5cc35036a32b2665cc9d179a322c5ef863d0006183c22083d5079215e41e985831996196c33782a1041617fc67ac6c10d6a1c0c3944ccb8056321c02b80810ee61a242ac8cde98ef00ac63b8c85190231a463ed09d1ef2405263bc02b00ae02043ba87731f061a242ac8c79213a32f25efcbcd000a32740e981d518022f746698c8917be32e47d1826c97bf015c087802b0966121404087750ee63e04344844d0bae210411a8ccb18492f360028cdb18da0f541e483cf18fa0a8463b8be119ea2f5c12682d7099e2f7c5e64ffb899e305a63bcc6d1ff6327463b83d5079e0b6c0ea81d3079231f4150820b043e09340138ca1239533d610581d303aa33d28e5c12f1135425e16b8bde9fff00ac0188bf69ff70f241ea8c7d054231b40ea83d5079e03e412682d698fb32745ed8c7d18da000c7fd8bdb0cb20f541e790971ffe0b6a84bd097237b0f241e78fc2a12f2f7c64e812f20d741ac17582e7136d41ae4d982f11385402630684189fff3fac5ea80c718c13fee30785790b06125c85584b108a53e661c4833c9e7300bc0158bec9beb012c8de4c6d800a31b466d4cf588823ce2636c6390006196c2bf83cf19ea31b431c80030cb61d243404cf5879215e438186ff0e5133ce5ed8bd5996e11ec663400580060f540e983c903aa00146608bd51f460a8466a4bd588ea40a45ea8cf1890e32da5eacbd708f22f52674c695197933662678c1c800b0014660cc9d0d2a337a620c0531845189e34a8ccc800b000c5ed8cc117fe336467481d503a63e8c65b86010056082c3268cc70882190c81480271f7231040258ce3195e30dc31381b51ff60012674c65b0c36082c2bf83cf198e110432185ff1f121a04378874499b333040ea81d31f4632dc5ed8c9d17fe043c01591d0998333045ff4cd58c320212660cbdb193a33046394ccb855a2f7a661c69f0d2a335a660d0990d2a015c0298cdf190e24c46114c8b8236043c5fd4c7d822e043c5f54c77820a043c5f24c6d8e8a1a02620c0030c36082c32d83d30b062f9c25186430bfe3ee438586b4987701347ef4c279f322512324c6490c8a1904648464999ea19246464c098cb63d92602c20b041a09aa5f3c43f0882128a58fc5ed0cdd29963008603192e013c63549458c4e193a49bc229054123961928349129122560e981d520111ff636f8c270d691dee60c84cf194514762678c18896b32642628c9a89631b2429a43338f4601f2001c0031939086608a84b3137504de4dc8a6501762cd2001c00319b902fe1e481d107a6299c59c815506662c7c1ce8338800702fc1e483d5054e000c09b821886670ccc5334137807e04dc14584b1096e30dc0e88a6703b23182258c043196d08660018bda818b029c08080c4828f074453381d9012626ec08a8c5e826f2f2c0218041007e330c34d8c01026e1c24606413797ce2fb45fb83c90af20f4c2c18c09068214e428e400380062ffa05bc05903aa03e41698bef0c6e32ea001c8e5017e00a41e483d5054e000c05b813700b2051c34d8c2517be0ab41698c890c6e08d465d87af08f63e0c65c8219009e31d20a3c0590872043c1458029014e1a6c2588cb9009e013463a8c39040e08643d087a50f5200243c1836f0186051c03e44b1821e11ec3fe4137805204dc34d8cc8826f0a2c0ea86431f2a11d424584b1096a03e4169877b197204dc64044b58d363092258c10f0ffa474a05bc003016e12d434d8cd2816f043c145807707920f5415380b6826f015c3158cba816f04dc4dd4003821e0a2c47280bf00520f241ea82a703a20f4c49b8213040e181c83387a10f520dbc6028c3b000610e402c841900fa11ec23f8cb519b201341a08c350652298c58f80b7028e0022001c60720ce1ea41b787a50f061e84103810f051601dc01483c907aa0a9c6208475000601f425881310c12331a258c02903a226ec4c68895096a12c405b804d0012051c61a40038006014c06284b51289310630390670f520dbc3d28783021e0a2c20c90210006031425a84b1184233142468608987724dc30390670f520dbc47280bf0052075442d8c3b0832408402c8057183e425c6414c3b8c0e419c3d4836f021e00a4663805908f601f465b804d186e33940da870f195d30163848ce49447331c23f8cd0928b30843048cc4926f043c14580bf00520f241ea82a703a6075449b89451f46012c111825f1446301425b8ca9190230c40da805700fa1dcc34480870dfe3302602c1d114ce2c7c2bc8583186e05542998b38944715e41e4872c928b01dc134870f18f924de1268c729263075484b47fd896e1ff228ec51d06522c823e4cf830f9123963488cde86bf0d7c7f848cf83a6068c0da81a718da31041af81969197075461d489781f2)) (q (ReplayFast.packedGroup 6 0x1fc1068807193a0f540e983c903a20f4c0ea80bf022a095c129824b0542112c2208027007e024c04d80970672265410c848308a230c44c6897b029a26d210cccb918ea0a1c10c444b8d3e32e463a8cc9096600d4143860d1bee11dc7bc844c817f001403f8c9d04ae225a04acc9d017e0254600814b8d2a301a04acc9d000a01fc05f824b0296112c04a89270215025664e800500fe083440380bf07920f5412582a10296112c00180950f01112e10681d303aa1104325802701363e520a5ccd70d2a334a04ac14b089612cc10c8095166a11dc2418cc88897112c659478183a607543c08026924f0a1c2628c788d3b2fec1438e5688a311445fb4215832a1bbc1b540bf80fe095c00240b798be31742628c6280ff01fc44d807f1ee201fc64e8005016e0f241ea82a1042a02fc08580a10c11042e2c2857f0af2160c5fc8287203d02fe049892680ff0f241ea80b7054201fc0028c9d00060f3c16a810b017e32848258333050e24cc84487a90ffe256c6b8869c92b7045430c8043100e224c05084569267309415a8c88866731a415a8c14817f042c1e783d505aa0f2405b82a103a202fc49288cd0182250a05fc07f193a042c08a83cf07aa0b5410a800503a6075440380bf0666009a403c1d303aa10fc021802682170f3c1ea82d5042a01fc0028c9d17f22fbc5f2810b056a201a437c7490e51201e22081d303aa0ccc44a80271f2a028444c43338126271c26c809b1389085603f895b042a0f3c1ea895b05aa201c1e480b7054201fc0028c9d10de257419984b3126626e41438b35012a0862499c9bb126525761e783d505aa21bc08a81d303aa010c44a80270bf225743428ca093770a1c4dcc4c71829257644c80a1127d21be0e981d508ee0ccc0218895004e17e43428ca1124a0a1c437495b900e0f241ea80b7054201fc0028c9d17fe226c4ad895d137211f423b8cb8937304540e889bb0136024c4cac9e7132a03044dc49bb83a607544dd802692bb074c0ea8043004e25744ddc9bb01423dc24ddc0c7125e0a1c62a495d88fa336a4adc00307920f5405b82a12031226e1ea83cf212d225e34f8c00900f0f241ea80b70542000c3c0c5e90bee19ba228c28718dd0cce2638c1c842b131c5f240b780fe001464e8bff03aa074c1058041004e3e8c05b825d18b60f241e7842b1952106c47f40bf88822fe465980b78966242a03fc00503a6075405b8cc5088201fc1058041004d01fe10a8bfb193a3dc4610810100fd02de5fd8c9d016e044c62f40b7816e00140e981d518be08547d180bf196908565fd8005193a0f540e983c903aa0a8472b82870126201a05fc2610142334c23c80c6816f3dc403fcc8517f6001464e83d503a60f241e781d505aa308415a889b1132009c02082a11cae0a1c4d9400587aa0f3c0ea8bcd17be02dc6628c6d19ae001416b80f9099e3082002cbcd016e2f645ef8cc500b202fc64e8c8b17f6001403f81d303aa083410a8e57050e0954656833308a2009c21f8cb508f64022228c05908a2013423d8cb4866732b461a91cb0666423a228c287010210643ba860d1f0632d484791cc842b32745e6800517be093403f40b789ba02da0a5c14b17f102fe0e981d51e723e8c7ff40b7800632740028bcd17be01fc05b821517a202fc31c820b0c1e196c34083d30b0613945f187231f721d2c35a89690bfd08561e483d504260a8405b8c9d000600145e68bdf00fe406405fcbd7098a2f8205bcbcd17be288c64e8bcd191600145ef807f017e02dc5fc414b898a301a05bc1d303aa052c5f68fa31ffe131460384c7016e2f920a5c0590006183c01780810eea3e0483a8bf7098a301c32d8bdd17de131c31b8cbb17c902fe64e8005179a2f7c03f800307aa0f240158781042631f415080bf1966406422540bf979a052c64e878107920f5410982a119162f7c0e88a67137624cc59a8131009a114459c80bf186600ac0ea8059098a106404085d70eea3e0c10a80f9197605546168c3d047240ca3c0cc9d179a00145ef807f000616141ea83c90afe15e42c187810542407c2628c388f03052c0158c9d179a322c001800517be01fc4ad824d1906015c04087750ee61e0434480c50ab2225a4adc059179a052c0158c9d191600145ef807f0006020426287750f02031444bc24d0416074c0ea84a12032087c013865912b912862c283d50afe0f3c2bc858303aa0b5c44b444b898a32f20a5c14b0ee61a243ba8c9d050e0a145e68003000a2f7c03f844b094213144ad8c39a03231e25eec43f079215e41e9858319ea3d924adc4c51f020a14015858503a615fc2bc858303aa3e8c80c8cbd089a175c2638f9b1976093464644a1850e0a146389019199a15641268c82889732745e6800517be112c03f414b993a0a1c5e6800517be01fc0a5844b80b2015c641824d18e1052e64e802b179a322c040407f83a607440ea8c0117ba334c664802b191611fc21c805909ba01fc1438c7504163e8c2508cb91532256c4ae80b5004e012c61c814b0eea02020a5cf810c4a052c225407f98022f746698cc91916137402c847f0056074c0e881d5199631d41058fa3094232e454c8b3512ba009c025822918722dd40a6815500fe1fec2254ccb89ba016423f802b03aa1314040841919d61dd42eb8781018a309465d80f905a632225efcbcd000a) (ReplayFast.packedGroup 6 0x36c142807b0f421ea440187ff08c213342659082896b03ec2c2857f0af2160c08286951f363ef40058f70820f01d408386450c4e33740e881d500b218a404087750ee63e047c1880308c21a543bd84b500f61ed614280dc8d5f16ac300869f0d5e11323bdcbc90b5602cc0e68049008e32f463c860120ea1a7c357c4a920fd192614f8e568c8b3374014802f0d2a12d60e881d5083231e2083c10700ea328c25a877a894300a425044b580d612d40a5c1211ee1041e03a83d5079e0b5c0838c991946133c0a58c18894300bc6358419853e03720a5c4b5024203d2083c10700ae01d405981cd0d2a2f240a5800b0052011c0408c79046e12820a5c6951792015c0598cdd039a07440ea8cc31f7a0374090829f185231e401782370101041e5e98c7e80eb000c03a806b0832041c5eb8c7e820f000c03a806b0832337408386450c921abc015814b17e11abe0018051000a02043b986891e8219dc66f4649800601440028c9f18023224675802b239d10660838cdd083219163da8bcb0d5e332220cc07519ba196c001806900d6041c02880050c8a10645fc8c83188e00ac04087730d123d047f682ad1372333a20cc00500060144083807500d601a466e865b0c8a192420c86411f723032324c02b01021dcc34488031896337432d883d0c923d0415689b919c519263388cdd0c9232447dc8c928c8b33246008c89189a00ac31b883f010233bc3b989b5137110666008be917de302c240883e80eb041c20c80750c8a3322420c57f079e0f4c2c186b50e461d12322cc1f19322fe466e86af20421dcc3448ff31906000c32286268d5f11d42438f97196501d60018051000a01d424086af17fe00ac040877310062f4460c88410d2a30a2420c06f182219c44204bd1800601bc66e84cf10821914627484180a208c466e801900360f242bc883d0c92337c671865b02011abe357802b17fd1abe61184810006014400280810ee61a2464e8ff3190d01d60018051000a327c6008c2500562f2c04087730d1201d4626806f191218dc4204075984a000c0838077030201d466e84cf19d61916322865b1b891066083800300a2001466e83d5079e3ce43da80810eea3e0c357841904760b52357ccc91932042c03d8c708833000c03b826d0482014466e81070f6a106435781470ef642640a546afa00a337220cc00300ee09b4120806f000a014479c8cdd020e1ed4040877310061dd47c18019193e31d46008c25189a427420c84cf107a32e43058ceb19de1abc67647b59f4a1ed45e58cc9090e32cc66a86269797120466d477b8ef63262083c00300ee01cc083826c8e77122c78f46318c62156411a82bf1831041e1e7800300da0f5403982d500e201440028cdd020e026c5e8873b1946325c63f8c19193e2fc4243906c8e772f2c39d8c290d2a309239dc73b0ee61a245eb884b20f233aa5ebcc8917a71a546464bd189163e5a5e5c4751f2e26366788cda820f000c0028107131a336c2448cd0931b01b4039805117963004612893313192f2e028807300e201b434f80e998422fec642873b014e0ad4074473b800240845e54107879e000c03683d500e60b540388cdd18fe306464f8bf11886326c0158489020e408465187730cb6190c3448fed194a1a0c39d8ca6979f321415a8c20979b0a7406d4b39967232c25e5cbeb03562fa2086c103021a2f9259cc4cf1835112e08a844b099e335a091c1d102452cd60e888ff118e07ec48e412391fe07dc463411f823e048c0014a679f8225e21a0c6cb0681271e1e485790cde185c39449bb83a607542fb85f9004d26e63208684936b0ab43448234931b408405380e981d21dca4aec2b5035e0d1c3ae8e370465256e1ea83c903a2075406b80db008e0a8a4a0c1d303aa08340398026924f183401d8e171bed03a63c280e8898f131c27080c718b9232e15a89c6912f002c07c48079936335c2ac8c848f6b327c2408c988f03112c08a469d8d3a235c454820111b91a7647d81f3115912be3de87f288a31324603444b899208662638ccc822b16142bf85790b0630847cd84c5183d042660b8c8d09923212080cfb902fd026e321900480ff12bc3f44005800a000c03f8bf1021a03fc5e98061183101fe08b811302122f2c0308be4800b000c62c8beb0202043c6098061179d000e04d800500fe000c0518c9d079207441e7821908563f045f581010229086604d80050006028c0e883a51f82318204dc0050006028404d81d303aa086444680268433001400180a1112104563da8c1280070014001807f012613fa05fccb719b611e4663400383a6075400185e90bd6009a001c003000a0f540e983c903aa02fc01385f7022a09848e8411583aa074c05f80270bee000c08a866e828f31e42678c14822b07540e980bf004e110444a8003000a01fc04a8c9d07aa0f241e782a10496045410c8cb3028e0b5c65e88cb19b104561ea83cf022a110466483d5079e0b5c67588cb099e309210cc44107aa0f3c10c82d7119632844a084790c4d086644a814787aa0f3c08ac7b505aa401205fc00307aa0f2410585f923a1025630c80430932115a03fc00500fe083405f8bfb0006025432d8c9d07aa074c1e481d504a6092c150869d022a009c2f4866e822b395c65683c903a20f4c01f8093186a0ce40a3832314c602ec4da40bf800a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec21f80a900b202043b988030eea3e040e68cd7178a32d472b862f20ea183423084a9099a41fa054c1d503a60834013843f08ba01dc2628c63093e031a02ac0b300b210e41ea81cd079e0b5c08b805501c2226c07a806901f602043ba87730eee1a24401879f020e201c23084c509862f246468c4f041212ac80181ab0a820acc157834d031202a4312405588ba04543c080551909046e08d82bc80eb000431c8cdd0cb6052c02c802d0c1e0f540e883cf03aa01d47de80fb01021dd43b98f830d121a1415684ab06660b547b280dd087e016466e802d02963ef407d80810eee1f2c64e8285053e0bdc20b835f092e128662d892718a9125e06384fb16690d7e03b81348667337401682d306660a1414f8c691bee324c3058723191d0cce0e881d501b9095600d8fb080eb18e432d85fb0bfa01d20a5ccdd0002052c11bc1050005052e64e814b19be133c611414b80b2001404087730d12000c0358cdf0ab2321a08bc62f0c6e3232083cc630ab2315a082c0190036183c080c65b0c7217fc340857f079e0f4c2c187fc816f125c78f402d993a002c0018047008a01240148001005a045c080814b016e09540828059167208dc1988107028d0cc666c8cbc846f002c0018045187a133c6074107820e06d43bc87a8820b32cc6198c71183e32ac30681050b7502de005800300ee0124016810102963eec090849f018e02da10cc1fb13ed052e005800300922f52080c001022e18fc0098cdd0c1e196c0808f64822f052c016801100263374000860f022e002c6418c8d11363fea0a5c02d0016000c024800119ba08c402b8bd50296226c65082190ee61a242ac82350c6e333210cc02901020414611414b8022004c30781178cb618e42ff81018cb600440098075879215e434081011081015602b8231020a02043b986890ab20864403402d8016000c0008077005a08c402a8049196e01248e98057008e00a466e80750ee61a242ac8cd1023631cc66f8927050a406203ac075010100b6000800b10b600b403ac11b19a100b6000800b0006011c0168c87009201d412a8cb718e632bc30685ba820f18348324083810625f40a7898e810705540a8897680eb002c0018045186d01560058003008e074c2bf85831f4e09a41d487070726065c2aa402d8016406c000ccdd00ea000423a90271319000666d807500ee33740e881d500aa11040838001005200c4017802d1282020c06e83330c910006083805500ea33740008117046e052c2208941009232da11bc07500aa00042208237128201246748c96846f01d402a81070002045c66e82370666335c34a8c9a846f325c640833100ae325c60e8105046e0202199c619210908de64b8ca106bd045e66e80b3039a07440ea800b00a201cc03680dd1f7a128414f80fb0e7631bc0408bc3190208dc60e400180aa01d466e83d503a20f3c0ea8001022e002c028806d05aa026c7de80dd01f60a1414f8081124e31ac199835e8943326c25a8c84822f0004083805500ea337408b814b8296321402b84a082970f541e7809b02960b52250c62b094112d66108105178e212a250ccdd07aa0f3c04d8cbb05a9045e000810700ea32741988ca1022e014c1af810501010d7e3b986891e822f5a198c0e1022f1a541984001820e015403a8001022e03ec0398f711832040c62c4117822e01cc082835e822f01cc4988116857b041461041179846041464e400180ea01542208941008e011432580730c02337408b8001185e30ac34a8c3d0cb624c46078053128a249c61f82851f72271a000c0550882250403a8047020e00043ba8f811f060af46608cdd18e6338403d8617050a02121afc35f06621a5460c435f81c20cc434a814b1935000603980810002014c0d88c4112620cc434a8c58866316142bf85790b063e6c0a58cd6820f1a7c08341178016215442c8f811f060dbc2278001186e233c0a8821a820f041c03a804909ae01dc62c84a7018d041e02a8441128201d403b8cdd03a2075406e829f04d9020e6378c310c360a7c117833104e1015603a810709420154014802f19ba07440ea80dd053e31ca02ac1d103aa015404180fb01ad020e34f80550106016404087751f0633740e881d501ba0a1414f807b18e5020e66e81d103aa33147de812101ba307c142829f00a631c404087a300f5015666e865b00aa011c0228049001602cc2c2857f0af2160c14280cf01063e047c1807b203e31bc25a811718a9020e1af81d30eea20140408083020a045c0d18c5d0c52118429e8f710332303c0d38c1086bf075402c805700a6320c60f82d301dd01560238045009202cc0e880db01f6132c3ba80810002016402b8055034632cc6198c711906311c30085bb06be32aa265ccdd1f06132c6188c6f0c06086c33783290c2e32fa265cf81198e12d63008437039a016431480810ee6200c23086af0e3e1c845df82070ebd128666e81d103aa326402c84b5094202043ba836f1f06216426580dd14ca14aa265ccdd050a0a7c03d8c6a894307440ea84a0896b01640e881d501f612d401480d6896b03ec0e881d501ae03ec3148bc1016607340e88049008e299464b8c6b01b60a1403d87a10f52200c3ff8461089a12a42d584df2105041e03a810701f612d464c8ca300b23ef40148629178202cc0e681d10092011c64b8c6b098a) (ReplayFast.packedGroup 6 0x257e1f88fd292bb008407849458bc6403a4a0c21d067d24fe1e883c707aa0a0211dc23b012209ba49dc3d1078e0cea499c6590e3524c618b86b4924f196438b48cf923a17fa465c939127617fa44dc313112b08e41b443d387de104c42c810107a6082c19d486b8fee3d3a42dc315004d21661f78f4b1eba0c5c2ff4857901e1dda37bc4130dee1bcc140cf5d05020f5a425c3fd15d5210617482ef163120f61ff883c907f3d641d5483d87fa2d3212ac2550bfe00840794807954a04145d8480581ea357c401c0e315991ffe024845a8ffb140474c47b58a0238ea3cfc4a7205a12723c2c50109d23a623c0c30d1c451dee0b881ee8ef319fc2ff477789be454a3afc7f708411cee33b86a48e6b1fdc211472184fa1982259c3f109651c7e0b585368da717fc324824506d11abe18984ca8d2f084c14846498dc61bb42ff4645897e18fe3f687be8c630fc4212462f843a09ca314c40722c5189e01b908c86ff1c741bf462580ae2572300c3e5216d0f3e36883ce8baf101c87140538c16014a2e7c3ed22f516ee26d86d28b0b07d48e245718b5e3cca2a0c203238114ae1f891128a3b0fdc88a44cd87c64382265c3ef221900ce019901480b7016c80044c987ca1182199c405066504561f98114898f04ac5e644ab80be12aa262c3ed22dd130e031909a896b0fd485844b38b3e4362197c3eb03d503f630d80fc81530cbc05440958c3a0252250c3ed22cd126e2d091a2892f126c81c44918b1a11be27785c288c316548e444518b2a10847ac91c8889b16a4272912e88973e5c81382a0883307b48e180d882df05bc0f743cf862605c47cc435f87e60d3e0b586d506790d3611c8fda866716b486643318b663f9215ec593236104162ca8104857716a42e042b387ea4492157c3150219097e068916c846f169442b421b89ca0622104cf2f0e6e1ccc2b4834f0fc507361e683c3060e0a8a0c4c2010b89052e2028ae2828f1704091c3650e69047e20790a68237100433a82eb1ed9045e25485910ae104563658726821b0b5c16d80ab2209042e1f790dd221904263738714820f01ac123410581760782080c6e510d503f6023829f045d02a609e86b0812b01348284075893611ba02ac10d17d603f460940538652086a016c00b1f29001603481a0800300045ed8005005a018408f402d800a3374016808b08ea02a4001889500a6409c7ca8cc7196e11dc668402d800a02a40e9857f0af20754045800300a6173c05080c71826317c01680270882131c4af402d818e316460983cf041a471c49f82b518ad001605480051f7a000a002c091193a04040018005079e01941ea806105aa267c016806719ba24cc4d380bf012a01d423e8cc6805b040400180670afe160c031855319ba0414016826100a900b6033802c80ab000c0338061079e01941ea82d5000a328402a89c51392117c085410181523ef2074c123112102a6005803d0005026e7cf805080eb2f3c64d4055800a0f541e489b304c20a82029c1291f79014601d860d1bed00b664c8ca300c21472000ccdd005a014c028800117aa02dc511405180a611d464e802d000233741ea857f079e160c220863d12820154001807100da0b540838ca100a211ac084855519be01dc09883cf07aa0b5400283d30e0e0d9c4e08075099231241a38cac80eb30441a38c1a80a311040168941190e000464e8053005a0154001807100da337403a863d08ea308c028857f0b06026c383855508d5026e625895d195d015666e8441005a2504000807703a2075406e829f04d21c3c6724053993a00b466e800107aa074c0e883cf03aa014c05b807500aa11044a084911fd60b54063809b194224fc013805101523ef406e80fb050a0a7c25040a99942001404087730d121e14054863117de0aec60b40a98b0a15fc2bc8583180e0aec7cd405380a6015602a8cc680a702a4016800119ba11044a09007022a014c7b880fb020232dc220894103aa074c013820b01d2074401880810eea3e0465d85d7089a0374142892709ba395a074c0e91901040602b8c8680a7110401689410202015c0298c1682030f3c220802d12820f5416a8c9d03aa074c08a8027041626ec054800119ba401c31e8685020103a60e881d501d231a208ac0a9000233748038441005a250464e83d503a20f3c0ea805100da0b5408384190201041e31e90048203046c0808697196a201c0188bc6820307440ea8c79197a03a63da89268153015464e802d19ba00043078003000a006c0548101128201b483480e91f4a406463b845117c904060168c9d00aa000c00280a900a2006400d8cdd0002183c5fc802b01021dcc344810700d6320c2ac81011999041e11b878081d300b464e805500060014054805100363374000860f00ee0f541e7894100e201b483482d502623ffc12f80e917de2fa45f2895d17e903a6074905b190103a608a80e9188a041c60841159952306c083c4b3119503a61e783d306e20d1c4ae8367183a12cc4ec40a980a2006c662894100e201b4074405580aa00ac5ff8055005e31cc66e802d03a2075420c4075805e00c40e881d5016e3ffc20c8c6e80ab0164016800119ba07440ea814b00ea015405b8fbd0242037407d8285053e051c493833080ab01d40a5845d193a00b400080550896093410680b303a607540358fbb004e)) (q (ReplayFast.packedGroup 6 0xb62521c6d90e711b3e18986cf0d861b4a4e3c67309d243ca4dcc3d104fe03544d9c045177d21be1f986cb10dd076e1cf81da917f22fc53580bb16790aa6154849a92d32f1442c49538d961d2424d48bf81723f3a402c79523611cee289858683b705cc07d81db0e76201242cc3dd0845076e3ab81da90af02f43348591181d213612481b890831adc0a28f528adf1b442cf856e900b0c3407d88048f371044875477f880e038c33d85af09be12a4162476f9016208425d856b0a3d1cee420885716a5076e0ed87338d96126a2b7c1711e61158601f817683b7076c52f42bd852642443df856f0fda12fa0edc3f30d9605cc07d81cf057a1e6c42b830d0e760f9405c827703b61ccc187884d0e5a198c14987bf0f7a1dbc8d8856110b20ffc3bf484d84ee02e41f28857039e03ec2c4884d01b62fcc42c485785d20b94598479b857a05cc07d8b531632210405c830d01b634d215ec75702e60af41f986cb1ad21c9c331879b15750af63ab8173163202e41f986cb1ad21c9c3948b5b0cc6162415e885716b11e6e1f280b905ca09dc3cd828f934e0a4a104c4070f8608220edc3e50f261edc0ed88bf051d1cce1f2833b067a084c0a28732928f09dc14747338e66076a45fc145138d216618783130fc6100c5c548078806101c5ca479b87ca0af4403478f8ede221239dc17315751cce4d3828e855f073c3cd4173873e0fbc399821d02e607447a685a10d961cb4335866d17d2467c26582af12b2254c45f82f513710abe18a83cb042209e417c8bef07de087415081d113660abc31c88588e670e7c1f781730d9608745f4919f0996084418b83130b421cb4335866d0cc6126c0e887490f1e0bd441e8733128e25d44b48f550cea13cc2d18f6c8e6720f417a86630bfe194c52183ab0fde1fcc797886314961ccc5db84f30e751cce33a87330dae1c5a525d11d16c1290e17a8a429367032c14e89b3004d290e5218377171e2a845ca4a439486292c550c4f3227526e660583771c251e3e5a98b9f17162ea427982ed080619d487943358a3a388a154c33522f905ce1cf81730d962a842798bfb17d22a5407d84cb062626e45d84173855219b436580fb0f1e305c1cf83ef04f2087417c82a1099605cc1e583171f7e035c5fb8f8e982f1e3c17c83ef04f2087415086cb17f60e7c10e84cb067e0c5460b478f873e306417a83df0d96132c189883d08461fc43ca878e98330aa433186cb17d208745cf85950176215c5f28145073e0cfa154c6cb17f60fbc396859d073e08741f784cb067e24ec18a82a9182f01140bb4c1587960e7c2654c139eb21082608c0e30239303e27982ed080e19d487b478f87be041458441bd8f1e06f2600c593180130362d790de981716847b7829d0e59301e2c983df1803053c0ef4bff8a0238625fec191228d2fee5f48bf986be2bda5fbc2d5004230225f4c39b17d12fd60a78f5297e3116c310804905412fbe1f7822916812f461f7822917a12fb6009802502ed2fa63ab913707de10bc1e583ef0d96045414d833a97cb02ec0ee4be38ce6391a5f0c31306cd2f7e2248ec497bb3cbc1994bd99c02357c15f8e1c97af3afc6f68bd5835e349a5e9c65904dd2f4601e82a0979f08ac0854bcd860a10ca5e5ce9f1d361a3474e464f88ea193a5e4c0651ba114ae209852a978f198c3544b4181a60a823bdc59f0ef52ce63f78f2f144529961fe83770841280e1ef8f269373280c1bb8a8886bf466c1af498d87be0f74535435f85ea0d7c79383df14bd25c633a86871c3925b62d685d691bf1b4434bc16b067d0f4e17a8f2686bf0d7c4b6919b07a62d1c17783dd07e61b2c1d08aa901721a5c3f888df172a0c4c19e833b1682084c3cc87bd051e0edc7a748df87421b2c1e98b4715521a5c3f883dd11bd215e42b87988d2f02e417783dd07e61e544198a6516821a5a4b6c3f30d960e844b681630b42467c0f7829f0e5925b61af83d30d962edc1d089b901f62aa405d896d172a3d347de8bea92db2edc1ef81050f2a1fc446fc3fd1e9d0f4e1f986cb07421d2408a87290ae6460c1e98781a0321c6a1e9c0fb0d960fcc3a487290ae6460c28084130e8a1b9c33e867f0b1215d408a849b1ad20e844dc866d178e0f4c46f896d12e225a40e783df09d2142405d8105095216ac5fe90428a5719fc33e885886bf0e843c083130d960fcc1af852b067a05144988aa916c22eec1ef82e907fe164c4c681de92631d243748fe70e511e068cd883d0f022d841748aa907be2f0c5db478181f61d2449888410f0124c636583f30e921ca42b98575022a0e8407d89b90cda19ac5e38b3911bf237c46e81010e821c4c49886390bfd2f1e14f80d70676007c01083cb02021d125d9c4f317652f162579196978726340824bc1817234d25dfc22306712d060a2816b03be076c2c980b916812ec62808e2494cb167453246978e5a0cfc3318696967303ec07a8803161202ec6964b3582ce0ce2532c3df100e041415e8b3c944716bc871488784fe0f5a3afc75f110d27660c984650aad272622484bc855f0f2c1e882ae938f084c19f485b8422216a467c67f0cfa233a4e2c27d07ad082610482c09383142c7f449bb83a60c547a549b98452059c19f49b59cee378c1a38eb6936709ac0328272934f1ef43cc481190221fd20b6c15d02da009a4c6cf590845) (ReplayFast.packedGroup 6 0x13a40834b3d800a03fc20982dd0ff2233c5758b3d07522bdc60d83731d7d2cf60cd8aa11b9d0af60e883f90b42126c3638281057a02a400e800f171526d62d083f9166a007420c4005919e1fe462280051f8a0ea407d87190cb2031c28284f71de5041e6c48b3d1afd001640180ff0dce3f141d480fb0efe2d0407980c70a0a2bac27b8d8b020e00144da4b41875203ec32c8265018e14140e484f7000a3612079c3a91266028c78c81c902ae02540d08071094500160798004967b0d246bc48cf81fe10443748fab07262cf41668c1d04220c6c38c8657119d2cf607d80ff1f563ff440184e90a02362a3fcc77f01fe0fac3fc4aa1954228620f3c21f16810466069816103cd044e08c8cf70226342a598c8dd03ee255a45fc0fb188d1e1633686c70e4d1dfe3bf80ff081a2cc42e785d48eff31bc5984223873a088c04b8268857b1acc18e40ff962e1dfc15e80ff0a3a0bd43c244df8b5e038c26f40ff857a457c331877f080203fc59e89c6900f198c08d473987c61ce23ddc3a903911dfe07f8af6857b03fc63782bc8e73164c86040ff98f203fc112c3a7179903fe63c8c1718f20e9c15e83ed18f2427c112919b22be198c7b780b3100e10cc1708aeb22fa051424d86b70e722aec07f82770efe2dea39cc2250936457c7b780fb2386185c5ac8fd10cde13cc32d867301f6200c2808d8681ff0f84188871d0cea09dc3b880ff0f6e1eec2b48f2f0f861f4439c82c106920cb2112c2bd18f2305c63a83ed157631f484f8aeb080a1c74566867505da09dc07f8add073245cc1e58abb18fa03ec60186cb067624cc11280c70a0a22fc06d866f09ee196c6a640ff84ee0c441f0909501fe424263ac1cf14bd300e55d80fb022a22fc06d8add180631d263ec669161131e615e83a507da10cc217840908162b342ea8aeb0936457c28e917d1ede1adc3318abb028a02cc63c86cb15b931e618883e10ee21eec50c87d118ad31de2ce853098eb0f84188909098e721fc28487e496732ce420f4c7188923b1a3f5c18d0fd531be57b81f714bd2146428833282df167c1fa80d302dd1e1607d8784948710145214aa5829a2a92636c14f1b5131ae0598f6e98d30fb487a4c6187da0ef25d8c3db06590af658b82bd1662100417a8bb122bd317e17a8c2a98bb0a741864c5b96920dcc5a64c598fde313e7978c0e989b05447a9430f8e721b5c187477d84ee0f843be44df8cf6137a15ecaf716623f2c1fc856d074a313421982e1162e201c60d8c4f159a306c38e83f9077a457c3318b0909e60af262bc37506593156006801d02f5313e1888aea989b0fe487742bd95762c3c1f082770b2202f415e4b35a2fa470c0bd4b31966a311459882f915ee0bd470d4c4b87ee476a525c01f0032292a624c3f707ad311e27485031d31311607d880301ea13a42808d649887007c00c80ee81e7007400b80f286af0dd41ab4b35966a2cc4620c3e9060a43ea37cc6f91fe92cd659a8b16987f0b847934b35966a05cc52f8add07c62bdc61c8f26987b0c6c1b44c3985ea2bda61bc2f90472103c7b5475f88021d7a366c5330a6a1b3422b4c35a02609a2619c5f30bf21a0259acb35166230c620583e9185f0be47e14b3594be05cc56e8b31159a30b457b82e907c62cd405d8b08985b0c141d29136948716b45214bc387be2f0a615c3db1e4d2a960a88aa498533d6439e4c2588023d3a3b3c379182613321dec59d21a90c3e1de830f0ecd137e25484df09a9308e0c3815298430c641b54b3196622aea60fc4e909a12e561fe840117292cc65988a5e983b0e4c1b44c1b82e62b72598c0fb01b602e407d8b30808309ac020827097d71b2438a4ba98ce20b7a59acb17166a2bda216c409071610b259ac3ff08461fbc3f88f2f0f2a175c2ad81e0952b19dc26a49b98d921c6a4d3c6c90e4911863b889a708c1201e4038b4d080a2d824bac65904e1213642687968fd70c641a64403880619d42d687ea8083010430f476786d208c41604153880a1b647e48332829305240a9876692b3090c16a42c786320f5a161c2c7076e0b0a39ec3e30b2605540ef46f787fa1082376c03f02e91aee1998b8286bf1e5c3e8832a83b7007c00880d682e71aec1c4817307e60d7c2d081db0d76103c18981d11c1a3d7411c8ba906d21ccc365833b167a089437b86e30dda192446589591c6225d21afc6bb0712076c35d840f06260fcc0b980fb13720d7c1a6823906d21b2c19e833b041608941118d630b3a1cf445f8bea8e7b103c7068a948def1cf47aa86f6952b1924222843f0a61221e1f990d686bf03ec0b981db07e61aec189840f13723d8c1a68b3506be06440c6895912ae2a540138beb110d26e64d989b885530fcc154842e966314042748d3a952b2cc405c8a948d772bac60d839f0d7630747134c1b98362bda60ec3771431306e0ed8c1988161afa5fcc6711ed91afe1f9839b22f11aee60c8bf88bb31afc2ec86ba9833076c60bc40b0b9d303e200911c8ef319f43bc4bfb87ba0a4a5fbc00b02ed2fce16d82d700d63eea5f7c015001603625f4c33b044a19ba4dcc9b901aa07541eb4b3584462cd25e2c3f30daa16743964bbf88be38ba5d8c663138d2ea617f8f2a973f0ff420e4b8b81b207ba59ec2f505e62cc2550c18716251d7e3af873694d7083c10682d6949703c48e3423d847a))) (q (q (ReplayFast.packedGroup 6 0x28ec37b4233829e2134600410f83ee041203ec67506fd015e1f98599229900a638180570052017612b8e80805300a423a8d3b0e0601747698cef1a4d0176381802900ea015c02e82511d0101d66bc8ee680bb1c0c37f8d3b0052015c6bc8d7f00ba3fac087807d1a56343c683803b064a41cc3d38e0500ea0e02087c0311b223c3c7408ea50eba09343ba8e631f0641ca02eced91ce23454761824d04a23fac7298e8f1b0200bc3ae87a320e5015e38186ff1a7600a402b805c80eb106c682405d846211d47698f0f1de601746bc8d271dce00c4677854f1fd637b46c883470c4a41bc12d8e6280bb09841328e631d4a00ec83987a10d1201742a78ee70c6e12ac02d82ad1a9a364202ed0730f421a246f6883b068e017477382331fd60ad46c8405788ea135c6bf8d7104c2099412b854f1d023b4c7878e631d4a37b401d834700ba41cc3d086890ab208cc78682b50c123642014c70300ae00a403a8e8080fb09841268d0880eb095c7d08d8680531c0c02b8029092e361a014c7030dfe3c3c01484751f2e398a014cd3b0e0611d42a78ded068e195c192860b00ea00a422c851700fa2f541be407d8fbe1f7443386890bb500a6014804d1b0a41ba02bc475206e015c23a863b005901662a690e680af125c3d887030dfe195c69d810f00b23a04787847508ae3e5c0148e6320e61ea41b7802900ae01f407d84fe8f631c0c69340c580b603143c187b09ad735ac801410f8e06043c69d4059a10211d412b824d04a2398c78780590c4f013422b410f9a4e06dc72240599b0a349c7738ea51b82355c02c810f0c4d361e6938ee708fe3bca6c2cd27036a37026b8cd711dcd18960188e811d4a18946f64d7f9a4e3b4c2428ef29af3349c23d8ed29ae33b4c23b8ef29a9b049407a4d4980c2029269dc7070e063afa35ec3250512085a2edc6bd0bb6418a696ce5b1d763c1401d90729a170c947674cf78f2a33d64228f1c95432a8489f4c298b023c6a20ecc29083933c62bd85cc824716a409149e789ea13e44f34bf7802e2fda677c47b035e3b9c2a78dec99db0f9c653842e99d3165c6744ceb8b020772674c5310af61742672c3ed0e4d338e81285be99c31d643944c238622308a66fc2f110b1337618283e9053133663ab917499571b2c6554cd789ca19cc78e86a510c6212266ac2f1083d334e2c7898a999f28ec2e24ccd86e6107a630c75718c1332e2098742999318f42354cc587c6077a605c3f718152f962ca8be499870ea4499478587ee1e123f5c3910fd5288e2038a22879f0fc41e74053806e014a2c2c3e30b0929ae1ea80010cc60f24153410d94d60432660c3ef222132ce1ef8cb2979f231c0fa88b08c2318445e74cbf8dde1542654c5a91952170265ecd130906347a1b5c3c306d532ee37d87169973294c1998a60996f2b841998af89807300c47d48df8742237a65ac01500160372659cc1303c1050e0ac8142996316a42d28b14995f187422d4c8b8b5226c2644cc89191532b61ef8d5a9917344c6458d1e99570fcc3964aa195422212091c1230b8532a68908842994f0f2c1e1833a994b058c0e54ca38b5210046ad4ca18b8a28ec1d54c9f803a003c06c4c8d8416323264dc5a10e593266200837e992f0f9c7d9477b87e21dea0afc50f02bd324e2438ec488a30f94228429f853e467a648c1970aa5323e1ef81e099133224764847b1db9323610782a2991711e468b4c898902121c7604c878b1a162c5cd4c858cc600020a1c513028527b62c6858b13d9320e2d08f6f01561062640ca97174202ec4f24c7f8c420cea54ec58f0b1a162c54e49638b7217544bc81f51315216e2c6858b12c51b161f986c50e59051e2d4814682db0fc442d833d0676082c0b64c7d8416408a63cc39d02d63c62623cc4713392fce1058bf2988f262c26489a8988b02ec5264899988a22641718892988b0bbc174892498732bc460dcab1099229520afc31502bd050e18a8142980707ec4614bf3841a09a25f0c79509912f3676d8eed0902346a5c5caf103f6296210cc219141e07d452a4219840208625a0c61908a51ffe30c87fe8de710443798c3c949702f405c8a588a8316e42a08435132607d44c0406b934e292a034c06900d62f8259ed1ad134a07ec4c542b985720ad47074aa1904e170a525cab115860b944d249a7934e2aac174899c934f0b8c177899e927f35241468e4a919f3a1473682b71d7922fe2dc8fc512f208044d24803904e17123fcc5a50a891ee62cf84b482070e5404e865302051dfe00b800b02f91c4e2648f5910b11b7e3b887b90bad11862ce89a686bf0304334846085af126c8a5915e85a3185c33742bd82b6072a155c15506be1cf212ac19104860db211fc60f0c2e1c4a002c0050ff230e2089c16503dd040e11f827081ff2a8457540f398860952002c0ff0efe001408180f3057a3f141d48f75117d041e1c982390556047a079c0ff020e104c16e877f000a040c37486df0dca0af47e2891d022603cc45f411381f6104c52586590cae140c2748779127e2fcc16b825702250af60028e22820f001407d80f5100635f2081c3eb21f5001607f80fb0ff2233c0028413167a3f141d482bd0e860b341688aeb16821964132850309d2041c0818d1c96830ea438c42bd923a03fc17c877f01f61b9436f841312a60af2083c0fb0a06) (ReplayFast.packedGroup 6 0x24463a890bb042e24143a48e44888b085c45888c70e9211145f68c6d1221241645881ff112114e62068538919f07e444848ab89de279a29cc751158906f6600814f037911160128013087e11142ce86c90a71219e407884890cb117c26847df816616ea3e5ca3b08411f265f088448f8f08040fd88aa8f13163c0fc87888f6705340dc47ad8d961d5c24d47a58cde32aa38fc6d10e3d14e66b481750a711e8e39e911f0a451e1e885866e8f0713748a946bd989e1e4a35cc441004a006c22289e3192118de32c84a287070f9c1c1462b87e60cf2303c09f039515660e885a11ea9154e7ac81de896f3b1c25b8d4e87070c4c1c1833c8a07202c2dd4443873e25021c0cf7d0b890dee422880b22510bde2038ca884a71394671424f9c4e0c946fc424b817e247211ac4e50b85085e01a87df1209076627885c281d316a489f40c583ea053c67540c386ca16f205fc0a70cb200d44829145124619cc2fb843f088212742f891450d02031405f80c301d2266478640c5888210fc05384fb0939030e7238c63133102fe2cc875b0ba20e942d985b10be217ec1f6842f08121f1a053c0351209021e3d18e9080f716c42a9405f8732325a02eccdd1f21016e2cd85d0806b01ec21f89e9006a2c7c12b805d1cde017c133805b04c2219422080a71ae210fc38487031d9e3b44192808706921eb41bd40a7887e27a403d8035163e0174133805b04ca338420d8e2a80bb10fc03d803513d22c7c133805b04c2219412b844108ee00ec73a805f1ae200a43848ef103b23bba02dceb108ee3ad201ac05b13d200d41308e6300f60174061805b13d2029c21f8ed31e12031405f8d9080bb016c4f4805d0069030e02d89e9006a0994752405b93d200d4133825704c2099403d843f0e121c0c02d8e8d1d0a392c7338ea11d4600ec02f81d880b700d4381870913d2099c12b826104ca029c03d843f018618dc02f8217046a1ebc7c1805b1ca23ac476786070d79016e4f4803504ca095c133870300f6029c1308709018618dc02d805f046a1ebc7c1843f042e092c05f8d7284970a2402842358bee17c42ac8235055a092c0438685119d092e2fb85f10d0a3c2a10bcecb1cb63c1c75d8f0500760766433808680b701ec05389e9006a098412b82670e121c0c0618637087e016c3d78f8303b234b476541d980f6029c4f4803504c2095c13387090e06030c31b805b0f5e3e0c21f84cf03b2181c1448217018a342c75841d980f6029c4f4803504c2095c13385f10e121c0c061863700b61ecc41c85f71c9e397c73083491cba1aac36d872f0d01031614484aa818710fc7378e6d1c9239ec73e8e7f0c1a00ec1c083250d561e9c43486b8806b10fc053807b13d211d401a84791d9613fc34d8cee806b030c03d8d8d006a133c77e4035814e3bec0618d8d087e3b2403d89e908ea17dc2f88685055a13fc07d81291c7a35440ec8cef006a0a2c25b8e790c6e03120ecc253049e092c75c8e9b1cb232fc02887a50f96106c17b40c393d202fe092895c814f029c33180bf08ea18aa05fc9e9088210fc05f82650001029e33189e9025a000403d84750886111427e85990b0e16c422f891680f727a42208025002610fc76085031ce6093c12582571d22395476e803b09063b6c03d87a50f061e1c07d809d024a04a47178d831a961a6c05382871dce3b7c06181d703b236d43918b5702ed1e1e4f484410a0639cc12b8edd087e3414760462b8a0a266487e407b888210fc760803b00260084844807b1a960a143c34503888210fc760862b1caa00ec4f485031db6120c76e826504ce3a447598e2f08363b9c01487091dca3b8c1a4832520e638cc1bd478782520362281c441087e3b043158e550c1a27a42818edd04ca099c7488eb30f0e03ec09281291c5e360c6a5841b056a0a1c83387c905ed1e1e22089e90a063b741338eb30c56395423a801b002602940d187871dcd257600d895c8f0f110421f8ec100761c243818ee31dca0d2483745038882331c4f484750f0e3a4409685028f0f11043158e5513d211d467981250252360c6a58ff31e764222315c441087e3b044f4826104b23b7474884830c563b6c68380fb024a04a43c34d07888210fc76089e904c23b74682c4831db611d4679c441198e140e77389990a051e1e6a587871b0533be58f812d1d3611e47464ce19d2a11dc7464865888210fc4324cbf9cb20a2477d4c77850e354a58fcb1f1d8a11e47764b1f88fa11dc764402f805e41ca4f4c9e908ea13f458f4bd58d922d5e21f844518ed27a621f844113d22c7c4cc8074963f110421f8b1f1a26345c23b8d1a963f110421f8b1f08fe12147604b1f888210fc762847b1db527a6220843f19e5278e2208445197d266622184450b92261e2e58586914b0a1c25548679e7641ca426c5190fd120ee183821d054920de05d90c48fbf110421f86590146128a3eec797104614823d8c40108411ea627c88a4822f1e7408b47a39d46150c6eb47758bc62c7a24bc599092d123e247902e8ebb142441b8f528d133dfc2df45d583fe16fa2a0c5d512c626ba21ac8bf1f8a26ba088c4350a82261c4f181f3133100ae0158111010118963398b568c132cf463789ae8bb7086450c854d95ee07cc52f44ab8c6e016c79d8050892f0fb46704381851237da1bec2891a890dbe0aa89e8849b)) (q (ReplayFast.packedGroup 6 0xd14604839317aa0f0c2f98211041606fc0ca833908e230ec6508d371a5e34e469983231ad53286008801f01b130ee106820b1c0637bc61d8d9a992303ec5ea8409081e0e4c32c8c6d861a3012632c30d04d130ee19188ec97ab302407d8011003e22645e7c0d51a792266108820f03a20fe41eb41e58726302407d8011041e0064108820b003e35046328e291bfa03545e7801317aa387c44c83d703ca3694191892905de252a44cc20d1c22103c62188991add2f5607d8011003e30246a080d5179e31941fc8bd51eb9226644c82b51279232649488b3029a23225e7c1d1179d302647180bd120d2f4e0518bd297db0dc407d80190046084432c86ef180a0c340cc834c851b0a341458df097cf1bfc1b44bd5881e0c325e7c40907d63d721abc31106ad2d5e26e9106812f025c10f826893671b5482f4805817a02ec53642db85b6201416a496f8dde041a4aec71f1f2e237a436c5970d921d54392886d215633a22b5c4bb0ad614824acc2e31c0d248e3a787a2923b16c448bc7550ba11bd62d28890887f0e9421f46f18dea1bc42ff45fb84f2093417e82d51eb617ec15045538b661d4c206874480370f7c2a9801a921714d461d853085a316848af849b11c20b42482c66319b123fe2d985990e8a19043a348f78802051a3d1c59b21b51ace2c986b28f4313ec2e946b382aa1e8a015c48500551aae31d86b30bfd18d683986ab0f4218d436e48f18b661a1a1a3c34b068e39a2475cdd90692374a453c005114d026604c808f004d1b4e39485730af21d147ae81008bdf17b41c483130bde178c369483f85de20fc8d848e187ee312c3c2872b0cd617fa320c6410e56196c0bf43318dd20cc246cc06d08d9231e32d86430bfd23063748fac9123162c2e0486d90da42fa42dc0490ffe116c0b6c61d0e5902be05784ac8027004c0b646c580261b1215ec01305791b3e00986ce8ef3004c3bc452b802614aa140c01305010436009810c8203004c080480580263022159c01305651b4e00986d28c93004c324415b8026056a064c01301911fee0098fb682ff004c0bf45ff802617fa013c013004d1f1e7ca85ed09591d062da86e70e811ec602184548f531fdc019c3730ded00ae01987fb00551df63be87f08f4b19dc3398b5e8c4b19dc312442789ce109a0eec14f03b901a6009840f04f20c4c7a689bb03aa29ac4d9802700d2256235cc3d1078e0ce22f4c5e91575033600980cd1ae91aa63548dc91a02069c6cf46a99b2a33e40d28cfc8bf7004c30d8c088bef003c7f7435983960d640e245f197162c222f4ca4d03f62ac22dbc6cb233d07060e08718842f0bbc42c4013842e004a125d15b1109086e411880c8027004c125402185ea1aa2009c021002502fe27c82f51941008601089048027004c05f821b124502fe05f8021112102fe20085a909f202fc2e242bb8b1e0aec51d801a8ab313e42e244c185ea35621c6d0451089093613c82fd05b508d61ed8379084103ce2d484f5006b030c2eb40218042092a012c5b30e8100860108013802623fa010c03517aa216c10d88f7004a1ae42b980f310863cbc607802081e7216c11a4025843616e42db8559004a248a010c21b17aa25bc46088450f2a008460388e0817f44d4421402589ca19cc1c64021804a12d40108b3480bb19cc6544035802602fc48b891c804317dc2f487a480370f7c3d84013817e247410d8805017e24742d38013098200d2009c0bf123a17c4079801300ba0c2400d802109ae13d407c895c806b02fc48e85fb00ba093401a809f0cb22f9a2fdc0f3017e24745e785f180ba442c00944c190863cbc26042b981c20ae2260c9230bae23aa079cb57049a02fc48e87a911ee170c42187d51e5e004c47889231216175c47584c101c203ca126c05d002602fc48e85890b1e163425a88d881e719cc883405d912202fc48e805d120a17dc2f885e90bf6093440280f30a021f1c6b248b185da101c881405d80ba20163ab880480bb23ac02e80bf123a22c410d80bf123a13e446389230b1e313a02ec0bf123a086c00988f100ba2fb405f891d11ee093449188eb05da101c33a8f6d0cc6168466c4c638b52175a627c40700f9017600983e91ec6004c2f8801b00b92fb620582fb1ed52f861f48f6285730ae45ec493581a20a82402d0d1002507662d481d88ecb1d343b244418eae045221fc2ff0855004e05f801309fa02fc0098441087e140432c80a109451d0e4028844896f0fb47e1449f881a1d0a053c3eb0531004e053843f088212745ab843f0882127c1308e570bee17a43378757002610fc010915f1dee037425b89351a9d18a6334862896af02fc272891c963f101c33d80e3181924d614689348f8f23ac071889088373adc20d8e98871b1f1c64c40358b8600d406342cb871a0b2a4f4c17b03dd0dfe202837e93cf07d41c0858493c71d347c2499987fe108a4aec0c7179e027c09a4941a352469a488c145016607721afc3e506bd23de2d489228c0319a430048f18bee17c43d48680919f1d5c87748b1919e231a215c3eb08551ea605f821b1239111604f84fc836b06d46cb424d89de1ea210dc217128211144888917116223dc47888ff06ea0f6c126821a9283085c2fb85f1004a006c20886e90e920b743a181990d0a0e4c8c949179162080447f4445842e24444a982190889) (ReplayFast.packedGroup 6 0x98c5ed428d8b5222c2143c4e7182109b68af81da842b0b94071878883cb1e544228490832f0f8c08240d78022007c06b8196816f015c05b4197841e082c1708197072e0fdc1504197841e082c1f682a1055d01f627c807c82eb0c1c21483fb022205d42078411032e2464473888d123e230c27c81df8b1e01f20cbc393041a00440118c0b22fa1b2c36486fd0e1205ec1b681bf18f905d621482f90e921052088c8fb111a080c48c40ef8032007c077820d11ce223448c84f91aca382415f8e3881bb0f7c2ca81de81ab142435940538cee0b1201bc385113500be15785eb041a004400c82110416007c01b81a3075224046028bf30cb20e5c017831f11be116406e8013194e0cfc0df836700a60d1c3818ea480a7004400f80d511a6014c44f8bc112550376106820b0e121bfc7358e4d1d163abc74783490c1a00ec838402f855e00dc1d48901180a0e5c32c80b7005e1c0c0148e23114e080c451402f855e02dc01b83a9120230141cb8bf3041a03740df836d068e227c4a88203005d03768be82af016e00dc1d48901072e182470d4053913e07dc4694037855e083400880190046082c00f8215006e1e1c06a839f02ea02dc08880dd06521c14387805304da029423a81971b4a368c6cc8da71a5e182c613907a832f23241778889113a053444540dd804600440ba820b1bfe388c6d487671a8500de10a82af0022008c105801f03ca05d405b862d006e37fc7118da911920a1c06e8d42806f08540f2820d04160ca40298037180a09b41c980a1051900de01b819680a70abc10a80b70c5a014c70f43298e121c2c6024053842a0abc05b862d004600440ba8d9d069a145c1058df10652014c3d388690bb118b646b88a903f622f2146c2af016e22cc2ed82f10519065e157824f016e008c00881750032082c38787090bb6065c6cf8fe11be638a419488b4806f0abc05b8023002205d42fc85f3041a082c1a28393180a1c243818bcf06da236c1a8868311ca176c6ce8e1d0a7a384c6f88e1f1c4200dc316863483cb08541cf83f303c90a3642e88ed127108560088019003e08541cf86cb0025085645d82150b3e23aa144c28d1a660a2469a48ed925624bc37b84f5199d23ae2fc85eb07f219bc39648db841a08442088c1c9177008c3648b34916f0f7c6098c0691670f6c1ee8928915b16a439b48a18e96126a1a6c34d186622ea1a6c34d11b62532449c5a103d10e5e1cb82f505e2224a1cbc8a105e624b2127c24f072d217649688b306ee24aa1cbc949129e0de445b435186a22494178893c86a30b9c175892c855f08441058c3b07860abc1cd833b10ba0e5a1a3c8ad068e23ac6ea434786a20d1c73248ad9d120d1c6ec42b19e5e1f8c1588736855f30ec20588e711c60abc47684090046006487c8197115a0b9c20488f306ea08341d28e65180a375474383510dfe3a22157c6b70eae126c61d8c610816102420683fb11c6247c476871d07c2241c48688f311ce230c861831104ee0aba1cbc397180930ee107821107da46f41eb4c35841e08441f48c8d190a0f5a601cc03123130ce61988b491af30d410081f511ad30d646e81f312ad30ce0aa88a8833f067c68881b319f5067e0cf81b11b5930261c7819697db2fb40d581b11b2d2fb667d81a519fd2fae0db81ab1bb52f5627d8fcc91b7053446d48e58032008c0cc402f841a082c0178e231c2638046f887090e06387c4728e20979f08341088e1493731d6c85e49278752453a489c3a9120302745f948d18b2e449a3c3c20d002200641058c3518090d5e36c83568d170e4c493434d829e054446840b78eaa16641068019003e02dc1fc915f0cc60d3489385d10ba6168c26b868b01e21064619851d05b2440448f88e7023623ea345c75508e3457c2fc85eb0f0d0d3605b91a5042b008c59a40b79186008c00880b702ea23b42cc9127115a247c0a68c330ce636fa0c5c18b1ca902de1d4875511da08542e98011069a118436489b9016e33a21a6c8c30022008c486817d069908561b888ed0eaa0834008802311862f5410a83c3077a24340be8155179e23ec1b988f3081e14ec48988e7123e17e42f980191e322404238868b08be19ec6db4bcf8eaa166420490c9179d085610a83ed22ed08565ea83e306e21d542f985eb0022006410888fb06e623cc10a8beb03ee174c44684fb013a3e24480886d08b601d25f5c8fb123e2fac04e8c3f17e52fae10887550b32083c44685d1005e15fc6244bd58eaa0cc488c88f306e623ea5e7c5f30022006401185fd03421bec0e38beb02f914ee0ca853a9297221488e48b98eaa44223d7c6c91e611d9e14388c88a9f0f8c0f98766869b05546d8424f849e0dd41b988b8849f22d41bb894a83cb0044011821104160cec19c86d102ed00be07d820d00220064108820b003e30241c981e50d6e00bc1a6836906ce093c19d8013067e0f9c06a81bf1a6e2fb4052424f849e23b21a6c24f03ca1adc1c9820b194e23b2127c39303ca082c127402f83ca0e4c60480fb04160834134826f04220d1432c8bcf061a103c1a683690a9e389c7058e2f0416400c3d78f831bf200bc6814bcf841a0044108801f08120da438190ef07d62f3a0f2c39301f608341058bd50812103c632839303ca2f54204840f01f6083461d836d0dfe31b261dcc9101f6004400c80a50346))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e42a286d907da125c35b83af028a40d487788d4903b1d6c25e4529897a1d6c29447dd8ce21b5c3ee47e7887a10ec38e85ad0fd11f7621e8439087616ac26891b90a8918d621e84390c691f2e3a987a28f5f19cc26847798ef224523d3c4bd18c2243a10dc4bb0436148225ec4bd11f91e263ad805a8f0f166c48b4779897a23f43b3c5b10b321d642e844bd897a24223a5c46b08da178c00584568c6b18d4416469d80ce0292293c2090f6d12f634e88c5097a469448744bd8d3a23141fc859b084a05140f680b3097a240c2768437087a10ec2c884bb101220347978823181e149c49086b711411a762ca81cf228a2484200871d087a10ec34e473f85d63c9a34ec5af0d391cd6200854e8a5b0f7c1bc852d09991be617a8bc28047104c01144bd897a13ec8ae46c58ce61d7a355c1f3116d134e8ab8424897b1be426b888f121212f435589210d8a231421b843908761d2c1fc915f0046198c20988e901c619dc2698817101612e42c883bd121d1bfe2c9814f0fba0ca237cc88f10ea248425e86ab8802447440c86aa8de3137460644bd91fa12f45ea888e8d9f208429046ab8b5e10e421d8673183d12f625e8fcd11f912f626b86cf0b3223f425086631212248438e85af097a073c35544bd918a16bc21b843908763dec0598673097a3f5c26846cf91fa24243b48671081a1d4c26b8437087210ec3678595017612ec40487d509a216ac16e89148d9f1d4c3d188c48d8b10dc21d810f0b2a20da361c66306d9004617e80108d6720d425d46ab887a10ec2ca80bb20f91a763f3894a8d0b1d4c2e8452989ae174a292c3e71f5d0ebe292855d0a510e8e1f986cb1261076e07183ff09ce080c2d381db1ab6109c1d783a3108518ae189862a8abf01f42af8b1e8d030764324cf7d032d19063fb8f168c6b10ec21e87e48c5b103c8c846118b321cb2307c15701990ade17c811e8217194c10e8f29056e042c13e86c3005d182e1ee8cd48bff16a458841d98b1a07622fec3f9190517ee3348cd68bf30f7465145f387ea07b22f7c3cb1ebd17ae20982fd1ed51766885877522bd14ee3a8849e8a67193426e8c0f0ce6217a26ac6d911ed090e5e3836c8023004412142d580220b52136c01104d90266008809888e30044463445980221902228c01111c10b4600882d080470044011443f802217ba034c01100d1033600880cc857f004436242bd80220af2159c011057d05fe008877882030044080415b80221922088c01102b5032600880c881af00441594055802205fa017c0110bfd009e008802680330f6c651401180320044088802f11f5006602a830b003102de1fc820e803310fc05b87490032015418088e6816f02dc21f8c030e92035a21fc8fb087e230c1ef80b7123e300c61f443f816e10fc02a910b123e0b842fc85f30bd617f4465918712c910fe48f840100aa442c17088e3089a19a44834429a34e250477a84871a3901f6203807c882b06bc68144118eaa411a1cbc5f50cdd00a638a80290e350db61fc8c9a833b003c005819c85ab074c0648a6a858f16147be834c8487103c13c82d504860fdc1b680c903a60b1a1b6c3f7081e09e45358fa90bf50d9e1ef8d5886a316d4373874908261d121a0c5b506810d3e51d8cde857f0e2415f42b985c60ae210ac4e704290d360fa82368693102c21f41dd8b2607721a3c37518450d060ca86f8842308443554335872a14ea198c59d0f5d0ca60f98c06821f0f7c08742e58e9e0cc2162c4932055082638e8208857f103c36742b987fe25a215bc60f0c210abe8d68c6e850f0e841a7426d8b6a1bc43a2424f8d922702107c74907790836206875105b9082e287853283b70ffc2ad855f09aa0b1440e83af0e6903e63e585c080471d2c47f401187ee32343318001041e08440088c48803f0fd449a4019855a17e42f986850cee391a008c11100aa006400880b7003d004600883c300aa17e42f585a1221619bc194872c803f244c34e401980aa0444008826d03b60064207824f120e007c461910b005d007e1fd83c3041e082c011845101660a8447140198bf217cc340820d0032007c07c88e705722f646b682b71ab9076e1368011041a006400f841308221cfc07c82870572076a143c01107f60f0c0888055041a083c1058d5f1ada35741a882b722160a8412788cd128602cc011426d822223ea127c371041e084401789011982093a0edc41311cd008e2ca8cb280230f0c02a8913077a02dc06b81110022008c108820b0d3a05dc6d48341069904463ab90bb00a9035e2388055911a09b402a80b701f6044406b417586e60c445d840d7816e246417a80d71ede02cc44c828707ba035c44c80b701f6139c0ed88e302ea2ffa143c3fb08461fbc3f98f2f0f160a1c4738c0f0826247a0efc795108a109a06bc8c304da035c02a80b703be163c1ef82af19ee0782157c0bb120d09b602a88fa81af03ec05b805503be229c46e895701ae280c3a4897283bf2cc407d82032355076e7b780fb0bf217ac13683350cdd015605b805511322464205840d07f6168448f88e70b5219d427c82ed01df24147b6405580aa03bc17f82ae81df102c17d8c3480ab02dc48c80b701f617e42f981db00aa0fec206868311ce03bc48f88c309ae077a02ac75700a9076e0fc88c280ab0fb47ae80fb1886076c218842f00aa) (ReplayFast.packedGroup 6 0x2dc433187e9178a14645d146e58cca104c1fc81d112a61d2424d915f0d821b1c3ba817f05023eac054831d193e224a332c7490f0a1144625817f0dca332a08ec78b174a26b408e87c910e205cc5c18b4307c2217c332478b935a21c408e8af510ba1b744d687c90f5e2ae23bcc3f912a6083c0bd46ad87ba13e42c680bd0cd21de42488565097e204c3fb87c10d591de61ee8845109e20cc3fb86ad8d5a0edc66f472782a206e2356c0bd0cd20a4a08ec9ad106e2c4c08e89ad10e22bd42f0866789f2052436e8cb11ab60f7c52e45e1935a13e43da41498b1e163454f411d935a21c40a482790bc2291c5d2817317061f9c1bc83ab0fe61e2c7b780b3023a038417c82b7033603fc6e346659e4e2ef22f0c149135a219c2f04633960e163426083db15b5178643885e10c66290452486418b1a0ec2319c5a103a218cc3208427109e1fdc1d583790ef119062c68bb518562de2319cf4d19561e9433186330b1a11345da4633884e1c9c320884e8bc3139c4388b9d174e46ec2c685c310861f54797871d12aa3d1c88e84a91ece335c31983b90fd2199c33286ad0bc1219e4d684e710e21d2428e8bfe8abf19b4335802e82932c4c4d684e7029221c45ff4149935a21c442f8c0b0d962c4c273855f159632c443383db029121c64388a4703fa2e92438c20303fe28e239fc3db0e7d21a62d4851e90cf2e144338b788d5f0e4c36586ae90cf1634627455f89ce2d442af8ba690bf26b41dd885d935a13e44d68fc50f6b1d243da485b8b4e038c41cc67716ad1ea642783db0f511f263e482f3165d20de17a8af4906b0f9c8bb483187c60782416cf7d021d20ae0fb8a5c904b0fac7b14679880219e208cc3f50231017e17d805e903f038c565481d843a09bc384833e8ff31fe405e80bb14d11fe659d80b9153d1f9e27c8bb2857319a415c47af8f5e21623e4c2ef15711ebe3f78f2f0f3d1e9620083fd17251e7e6078b148dbb100458a45e18dba20e42f041498a3e2c52003c0070291002600380088bc3001c2f04647893a191c3cf4731a1161d84439467987fe2d7a319c6790e6218cc268477987622e12393c3b117251a2634387a51c8d137e26f8819144519ee17784e70bf11866206875121d9177e06091968bbb10043bc4547881a278a2a2c40b096d14ee33d84db21c90e2e204838b085514a62ad85650daa2f1429b86632165147e20082eb1e4a175a21ec279186e047c33880e116ad10ee1ee903088730bac1ff8d5a886f19ec64c43b189ca19cc64c43af88ce128a1a5c75921a10cf63e4849084a70bec79641398eb643ba003c007067a2452003c2530a7623f421d8545075e163c2ef8007087a177421c85a5046e0ec4421884510561e542a387f91e360d2c2948138867b151412983af0b1e0cf478e82530a7623f41d788450f2a1ebc78d433d887624843a48545121e186447783f3075e0cf42d38890867b14ec47e843b1242358447a83fd0a8a1864477825307be0ebc2c78437087a2114427879510421fdc78d851f0842051435b8371067a0f2c16e453b8d12105c2a2820d0a762452344c43b124116fe1fb845316821874393443b875e094c2c78545087a10ec8df8cf48a8b151412983af03ea07ec21e843b11fa248445785a9237e21fc2eb8c1711d1151612983af03ea07ec47e88af081a173a29dc3af09ca23f43f38253075e163c34485bf0dae210c29d87d50a891a2612983af0b1e10f421c86890ff11f9e2d383ae86370c6c8eb4619875e094c39e81550f2e208c30c47dd8dd61b8401747af828a0cc23d3c3ed0e9a1ca231fc63f0ee11e36336872c8ef3316430546db8eae42ea362cf6f22fa183c04481930f7518d63a4874122be190c3a487410cb60b42315c0cd1edd116e0b1814322da03340c980890389094e12983af118a3dbc05985a9086e10ec484858d08b5186621b843d0b1614822a9c3db0d891516338854484a72314129855283b719c417481da8aa7154c3a489208aa7248448a849b22be0fe41de85530ffe3dba2a9c6c10c2e10dc21c874108e23b022a2c43908761394268425384a62312294c78d10e21b6a269c2030ab10e0e405901c84a7094c8a88382832306340c880cc87070e0c1d7890f22fa3dbc0a280b3086e10f42908825101e037c48443838706134c4b5859112cd134e2c5858d12c112f63ab800487771d240024253915e094c46243b1887a10ec2e083bb10860ecc1d887e884a70ebc12984bd11fa243c29482010b4a134c2c689088a5312cc47744d387b60de41ddc43d087603e41dc83bb20ad12f62d284370876243c484859f0b1a3dec059845b897a16f443384ba809b0fe42d0885b1126013404a845b0c320db225cc3890c55094e1c184370876094c48d88c50b4a162c48484b9097a31ac25d44bd8706136c48d44b9886e10f421c8809101a20ac4118547034a1482129c8c5086e10f42d083f9075e16942c5825309a50ebe48d83838ef20e0c29484bd12421da43ee8552870712f43d38437087a1c743bc85ad075e073c2c987e7103e18d4290851f0db205140aa86b711ea0e0c47743af875e14a425e84970d6e128433187a7086e10f421d851f104a203c25c8908875f1de42d68529087210ec1d7881f0faa1eba1d7c7790b5a14a421c843b075e20c43b687ae875f1e9c2c487790b5a207425e8437087a)) (q (ReplayFast.packedGroup 6 0xad652a84cd15a5031657885a70e7616342e188430faa19dc31c80e10e76169c2c685c310861f54254867709a211741fb85b5018a168406886e710de144a062c5a70b1a170c50786771092218c422879514aa133456982b50d4a198c5e28af3018a02cc41d42b585c216342dc85c3108621143ea87951016295433b8639056a244c27e80a1025e02cc2dd81dd0cc62f145794913826a38e45e48e08921f333c211490d8b1a162c51f490987ba299242cc3ff05c62162483c3df0ded1ebe1758f168ef319dc33487ae8e771de410082191412080450988bf0e763dbc8858a1b0166281c481ca2304ee0b8c43f88330cd22fea480c3dd12b1238e443817b993e05ea46fc0c91ead21c601a8af88ef31cec45f8219235e442c5618af115f218a4558473b8e9216d43a082190b423dbc8be91c3210e1cec3bc47af85ce1a9235cc4db13bd010638580408d3b16e4280830d117e1a7483584e51c311a762dc8501061a139c3d788de8aab00f434e422f845e012c0238892807b00f4438426b8e0a1552032c001120229aa009c21d0c5e1ae413580650026032c47546b9807e1ae45e846838b1a238a17bc67505ed112e7cb844b054518e62d391068aa3196c31c86828a27155c2a88ff10a16144a0a5cb0302964472480c66312b523fe2c780c491fb06bc6f04667843a199a47dc0e3159d23d60e588f3812a128a24ec49d094a23be0218cae91db3f8c68148eb843a24ec7ab45f3804e034c058427b84f617ca474cc4f1621239e188814d18ad239635b8bb091c713bc62748e18b3a26ca46fc0f51aca23760718ac291b7157c65548d78fea200e272880283d707ac2dc850109ca38d246ac50b0aa201c47fa48d388020ff457641df83be323a146c4f9051921ae435884e909b163c0e785a7020a02ec2548be50766213406f48cd85d22662465c58d14b123261d88a60918f16d43a4879a918b0ff42a748c387622b7a45ecaf315a61cf452a48bb8a1616741fb86c9066222d685687909167163c2c58a90916316a455048af972e2a3439e8b6c838307042ab48ab9dea1a3477b48a18b722282454c9930e7a273a39dc1d30e751e361fb86c70f19229e0418997130a05344e941ef87ea009c069816103dd228e2d38b56914314144558ef2913f0fd421248998326063c44c489d84de226e31084a28ebf0f6c33983790ebd22660698f6e8dc3168437586e108a122463fa88270921223e4f683b0911b03843398b56911715d483046618cc200ba444c401046921d613c82f9054120761cf881c8dfb1f7451a8373145d144e2ba851313d119563288655005d1b8637086fd0d691f761bb837916d51f1e3e3858683cf09e417c81e68a230db4336866b0fba14440174871807e224a433c17b004e032c44946b58abe0db2288c5110d69217e00e85132169079e1fa81e6811b0e7417c821d011a4662019c3db00651fe60c987f881a7032c069485d8632312241bc64115ad1f9e2c5858d16091ebe17a8e188e0f0e6435f86cb088243e414d8ca683d716e40f5860908cb1504112c757044907ae0f587af069222fa0f5c46502320fd40f589a9135613bc2d0917d1ede01340ab80cb004e1c1c41b89d90dd61142383c5b910ba031a232c7af17c2080c27c83f503d62bcc08c917d1ede01340ab80cb004e217c4ec87e701321194383485f95e216e4577885d8a0a2f7a41bc02713b21c143f347f9831e009a3d7c7af0ff2267c4d4820d191626c4415c58d0f91207e26d89f08ff307fc3d7820d0ff2282450d84df14251fe689e87ae8fcf009c04c918c8f5f22fc3fc88bf0fce0fd40f58c8b135626a44d8899f09de1ebc63147078e0e128a3f3c203117e1f9c57c87f9823245f47b781570196009c0c986358dce18d42ab47e784062bc426f8ac28a77101c29d45f3819602c42bb85f28f9345046314383870616ea3d7c3650fc11e2e4d685b90fce14041cb8023135a434440f80f51ac9199e35c910f067d147610e8f57054a1c8c49d45198cce008c1cb849b0d8243e428e85390b4245d41f6909f0eea1bec28c8fcd0dcb3ddc27f45198046199c2d0839722ea173c20585390cc626b400287e70a310e5e3ab8022815302a41e0836d0bce0e5a333c0230f5a318459a85a11ef6327c0118757053b16847bd8cd9053a3f1a30fc017001605ea306c5a10dc914666588acb11622c5204dc61f01fa0db2011c9ad0136008c4158af4875f19441d7411d84720e4461e409b823a2bd44d680230136015c28c83d31629026e8a2811c80472bd44d682f5023a1d541fc915f0cc6026c011860d176a13a489d460d95ea04743aa83f90136008c8af8663135a0bd48c28b14813704743aa915f0cc62bd44d682f5013613a489d89231769026e4d6811d0eaa207c07a91a5009a457c57a82f50b3213cc6c08d7d1b160c3427f828508a20a6c23a86510c4635dc6c9860d013518ce1fb83bc82031e1408045e18202332a213c0db0ff2350a08ec11d1625034e0698026823b26b408e820315e904762f0811d135a109c17a86668a330f7c1ed8a7c884f2e7408e8a93084e26b208ec9ad023a2bd43e48ab90d5a2c1a08ec5e1023a2bd44d686dd19620a7c31942438c9a1c24121429f8b42058c36583a119560a7c44944278b1e109c42188450f2a202c2d3858f039e02ec082819717ca16ec06f84a90766) (ReplayFast.packedGroup 6 0x447433984a90fd11a26062895922ca1d5c344495983ea29724abca5d099a2b6a4aac6d91bd525268e18fd522f9250e5698c4d15e51fa626883b90a7e1fa2062c24d142603141a8894303d62524126820112aa2c2a4a1c0c506a20934585824d1292250c100895588762ad24a0c379128125462008b0a9287442c4a1494f87fa2b924a6ccf70b09250e062824d12860d445854943849a29644a485b9049a250c2f8894b8b1e0ec24a4c943049a2bc24a0c37716c9248617883aa91ff1d5c44348e394b2133456b47438e8617123d4c58d133623fc4f9472786ea1c9a147c66905e20a3a389c2f10e251afe2c68201076112de1ba81b8849b093435f8a0f096e07ac4bc88bf140e190617786ac896f12dc320428f87ba1c4c1db828e8eef169c3d484908c83093435f8a0f143613bc32082192216462c5034641849a1afc507864114351afe10680c50816093450d85a9124207ac4bc8a0709e246cc35f89f688570e9421546d387f216847b791c322fa0ef4471424d849a12de1a880c4849b093406284b7117e0d244b146bf98c21afc4da44b789de09340f580c50da62af44d882f30d5a12dc57c46d3849a07ac2c680c50b52170c422880b1282250c3bb85a90b86213c3fb8ab10da622c417a86d71e2e00dc5574943818a12de20582ff096d25062c685a90b86213c3fb88450f2a311c4ce8349134a24f62008cde92771d5c2b6492f847209ba496c67311451dde05e86690eed1b4e3698ab09257103c7d747ed931603044ce47d38fda1f4a126c92d125e24b4495824d018a0d4442787f710863cbc100858d12720ddc37b893b07ba303c55e493b8402234c11a893b003f0bf410e801e9277303c56f493987622bb200fc279003d24b62c6892d126b13bc2d385bc925b24ac4908ae1018a210c79783511e8e2be2495c92b125a24be1008806925b24ac490858d09de231c8d785bc9257031442187d50dde0e4c180896f0c5a247e070891e8da71b4c55648b781d603b4013488d889244a218cc0e1002109364908219049a0c64403858d108a213c3ca87f709de223452683dd05e23c5c6518a53118e2982446c3291e3613240a28331156d0c660f28c1a849b24841268219100d09360628351109e1fdc42187d51e5e0314490821912560c644698235116e298452885a90e6e22343658671182a093245bc84f0fee21143ca83df06523c6c210814506ee0cc45734319818a0bf413c840f07ee004407080ed116e0b543388c491f523dac18c8245045924ae422879510863cbc06282fd124208642c68af9056a01a47a38ae080d30e2403449298b521242492c3dd149924868b280c491470384451491f8ce2228a48dc1f514c1245626684c9164d03be2668b6a818b031410680ee91cf284c0fa8a5880a713bc2d384a900a51efe27789130f7e1dc2077c91511ce03bc56348e7922a2c2a077c91511ce03bc48cc9a903fe284a077c0ef122a284a077c0c5122a239c0fa8a5909ca19d48858ab5080e0b9c2d085a901dd245648a8acf122a239c48c899f03fe282248cc91514120314473891509de07d45278f6f221602cc55586690f1616ec404880b1e5e21847a386a515820b846344915922a20ac50d491591ce20ac0ff89b10db60312489c58d104e1fb47b0482b8b5220aa483c5a9006923fe0a788ff03ba15942b187990f2e203c41184bf0a46198c483428f8992030414749078d6e339247dcc610fcd23b66308a9c91d302f462248e791ce031410686870f1639020f2c5a703c9239e062820d0d0e19dc72048b790861f5445147fb916e286a116c0c90abe0a9c152827d0ff608b401748b794c2279c56f488991d22d7241fcabd09922982402c805133603044df483b8b721a1c2808ef90ce619dc53b86011635201e2d384908f1719cc567477989ea2bea35cc4dd0ef1139e27386b88e7723ec4d845f38ff617ca37cc1f70df11a060fc86808a5b07cc296410b873e042a0cfc19f11d91b8e1f188e68137011c04d41018e92040208ec40f023914961d48f18881310242924415835a10521abc40506ad1b4e10088888b6f0e842db469d83d61e2a18dc6e3063518661f38618856f09e415b4037881e00da21fc40f087d18e63a486d28983080c2604357830e0d5a2dac1f7107d0aee0fd82ba80d30fbc034455b87fe2b1a237c3ff08022b3a21bc4e713050b761bb8906818b139406241cd8b1e163453840c585ba0734062873b158e190456742dd9586073606281cd05ba10dc2c6858f0ab61f9c52c86c9100e0db221bc58d16150b760e680c50e7610dc58582eb0b4e11bc33b843910920f6c1ef886315be298435286cb0d8507360e6858d15e1073639d80c5235e170c4218f2f14462be2062c0c50e7607345638a1305d6231c5728ccf1e2d0736062873b039a2824463874915820b741fe83770786083c56488b70b8a293c42789530fee00cc55f41cd8b6a031439d81cd118e163431c85a708de213c3fb88590f5e2aba31cc5a70c710736062873b118e169c2c685c30c721d2428982dd0ce20ffc42787f7046a212443182eb1e2e1a945688663043a073231cc5c3109e1fdc4248863141a00cc17586770872282c35283df0cc627dc2d08caa818b03142dac1eb0d3903160628ac28a271d243a040c58e76031457885a70b1a170c42488630ef22ac2062c8c70189))) (q (q (ReplayFast.packedGroup 6 0x1ed20c4c7491c7501de0628519072d007e03b801f031208647b780b3018a2bd42d28ab10b1a139433483828313004c30c801303121d340dd86d2831307d40ee898a80ef004c03b89530312007c2c680c515ea16942e088450f2a306a0c4c18900ef1634009807703ca08742d285c1108a20841fc8749077a126c35b8942843b07940628af483cb004c2dc81e50e9a14042728ef283cb004c0eec751217506ee1f5840d03a21d348af917d1ede43a426285d9200a0a0c24f83d706b6452203bc01f00ee163406289ad0b4a03be2e088450f2a311a03fc22702fd01de2c680c500ee06ec57a4077803e004c06280ef00fe16342d285c1108e09244248863108a20843ca81dd18c201dc0f28a5114b6061c393407798c20fb403b893106061adc5378c4d14e5077635c8a4c80ff16342d285c1108a20843ca8843099201fc2668c61164103be2d3821c803f007c07781dd043103be009911703ea262c1848234803f03bc00f818905650ad61f787490d9604543c2866b0c710ace00980c503362bd457081870e92373a0c4c6190025007e07780c50312007c57a89a501a216342d285c1108e09245698893028a2b840c384b6846b0fa487d421d8b1a1244422879512ad079652984cd15a103be07783a30025007e00f858d0375007e2c681e5003d03be077818903bb442c4d241899882004a077c013018a03ba03fc1cf0a1230040ee814f00fd03be2c68189037603bc2d285c1108a1e544c584cd134106ee2d285c1108a1e5415a4189935a201c2c688450f2a007c077c3e9061201de3a8842c803f2a4c2668b7080270c641008427003e004c03b81bb06ee190459540778026007c07d80ef031201dc1f881d10b4210640dcc27f125501de00983190402007c213807706f21904593418980260c6400f84f10312213c3fb842704020e12009c3190402007c27881891092218c07784270372087411a80bf06e21b2c17c82f50936090c009423584021f7405f421d89e2062442187d503760ddc1d941bb840202fa0dcc319003e13c40c488430faa06e415b891f186d06e60778319003e031420b80fb004613c40c488451042163421381b907ea08741c041b98632007c278818910861f54213807706f2216c5a540778632080405f801f81de109c18c82010b1a031411a801f162a16942e0884f0fee2af44848aec803f080420b858d11a60acc19c801f004627742d28377030e170407c8843108e0eb43eb824906a606ec0dc82310b4201dc0a2881d110d0ce61008b150b4a170442787f704022b3c3d78aec8567234c3ee82010b1a0acc2d280f907b6442c4ea42b3a21626b211ac0ef084e0c640628529046a0ce418981d1081e0fc470685a107120acc5f48caa867314a4100858d067216942e0884f0fee0e1219cc2010b1a2d145af86790b4e0f7419c4235818a0c6421380ef0a5208042c682350b4a170442787f704022af437b8ade870b2af442c8ace846b2e1436e85a704690ce617184ef1ab508761898385043a0ce442084ca8a53442c4d842358402224411a40ef818a0c6421380ef0402163429485a50b8221143ca883e8def0de4490452984022a9c3008b4481df16343d480ef0a52169453088d307be08042e0884f0fee21143ca84211ab20dc417086cb122114a62c680ef04022a9c3d28b9307be0ddc37b86ab0fe21fd45dc87951016209c78d814509de14a424840ef84021f743f485a50b8221143ca87fb07fa03bc54547fb8402170442787f7046a03e41ef8a808fd31e943f447a9840216343fd8b150b4a170442287950f5229823fdc4db0ff51fa65c2854f154d1ea678d814509711afe53c8c3714dd109e35f83198632109c57c443d85f210f22eac843108a3cbc3ea882a8adb26dc2648992869b076442288430faa3cbc1a644b98d9612e21a6c4f110550c6618c80c5084e0d3428c89b10b1a169427885d5108a20840ff83eb0f5a1d5c630849b15be1adc2b68c4d11110ece42d8b4e870312cc588434d869a07fc2788c2d07020f9c3ab856d10750e06616880507022a0453683e10cd21efc1f687570ada29da1c0c34d185a13c40ff858d070224521a6c58d018a266c4d681cf03ea0d342d28843108a1e54410881f0eae31844f987a90a12053c600807f8a420ecc03f442786321fa42134965830e268a3f4c0c50fd214622a4c6d90a9114fe1f688ce884f0c6427784270b52163429f496185f643d2415c58d0771109e06289ad03fe0e5e4d683970d3a109a18cc0c5063220ac4b091bb0b1a13bc2de88451016442c599866918d616ea4b0c0c5069232c42c684ef0b7a21144198acf22162af47b7866904ee0b9c059829307c21eb456f495b97ba210a415c82b018a16a42c684ef0a7e2bd2415c31912b616a42c684ef105616f44218f2f18c60ccc1a48ac09057031441583491595256e18c895987d6233a1c5c30b0715244610e88eb12220cfa48dc4e507711fa62d2858d0d1313bc29fc5bd1086211479787d507731c7425486731ece4474268853f07721f9218cc0c506322c5448d8af90d12066c57681870eae373a344c58d196217044228795107e13bc1848f2b0ff50c660628cb10b1a1a2410c8a5509ca170c42188451e5e1f543ca84c915ea0ccc5588ae118c619cc561831916ad1a2638e80c51962163434484db0b7a210c79787d51ece) (ReplayFast.packedGroup 6 0x1e44587411d823a08244c68acd1576297c57582eb0cea0ae2104c98d08022b3455d8a5f05d619d433482770182082436f87b70b5a1f0c58982c104620cd215cc2770a4e082633485de823b3dbc20e8f6f0166466c08e8401159a2aec56e82eb0cea0f7413b837304121fbc196411d9652240c5a6409b845602ec15c809b2216297c2ca809715d6442c52f8301013a10040468add06e632cc08e801a8137100404d838c857302ec11582b9159a0c1c39782eb12e10ae615f8f6f233602cc20f82b90e7e2c92283c68717c5107e21d8b18883b0ea404e819183220722046c6cb011a107420f84428287050c20e441f803a05621c6cabb0e26297a168c67505d63ab215fc2bf15760d7c52f42bf96320e3453a42bd825e03ac15e42218cae0884139422b85a22bda086c3f704f20a8c7ad8413137608ac086867f0cfa14ac2bc82be838f40440b28191038d08fe3a4823e82170e84183809d0215025e17e82390fd60adc1c880968217042c317411d828a02cc292913880ff0e543748255013a0c0408382390fd609a408e862d01d601fc013432d8c16107c1758b1885a30b441968b16812f03b40758097004d12c64ae83a1013e3cf2196c32d0203104c3a48100883b0bf413c85288747104c17e827907ee004407682d5070a3ea411682450cfe17aa196d10b01760cb4566883d0e9202ec1758aeb09ba106c56e837307462c4c373841c88e3155c44584710e55107618383a91d061c6432c84fc88370ad436583a1077f0f2c26543a38e9213742548a5f0b2a18cc58782eb18ea05541b9831107460c1c1d48c950836152427e87cd11ca24ca196c74907ee1ba47d58fe70e56412c46042d181760cb416881d7077e17a420e43bf87be16540e784dd095219a406084bf10261e740f18145162e0bc433484dd095212fc40987c117f60efc4048351162616ac2a4907d161e141c2ce84b085a30cb41688aa9013716847b7917d1e8a183c04d863085a3104c3a4823f05a2297a2aec09d060204ba168c1d10b4245f47a283f90bb2126c16881570b750cb626e84a9065a2d845a383dd0cd215745548595018218fc25f455d8cd23dbc8a880b317761dc42c88644865b0cb455d83df0b2a0304334878310262b343e08770865b2aec1ee86690e920cb452f85a11ede45f47a2855d093602cc0a28add15d61adc8cb8373062243c2196ca750b423dbc8be8f4522a2157424d80b3028a2d245ad8b4d18b61adc2c88311065a1f4c3c14631811246822ddc6b11c1916be27689c882b305640b380268abb17648af90051f550406332857323061d1433e81008a53023446f441d851e2aea11fc79b0dd23eac1ca857b0ae619fc33e831b005e1b1c11f872487470f7c1b9841d161d0e361af828f16a502ee50c838d096e1d9c05d429d8b621e2205dca130eb23f2c1f688cf053a125c360911909421d643ba80db01761bec26e86e51a9d0a763ac829d074512de1c690b9143108a61148026871b28641c68529096d0d6e070835a8aa712a433986f08a9316ac8ca4529941e152453383f50b3625e417a91271436100429489c68a93283c50991450b32446c3aa90c90c6627dc0e785951436285c50a84a9181e16bc38e8c728a53198c8bf44cd8cd2431a25bca131432283c25b8a0705e2133226cc2eb05ce2882266ca0f230e281a25bd1451435127e2d584a909b2219208bc1cf2186142408b42a98e9a0aa2216c8630d71109e1e3827f083102f605e846a8767142408b873c82bb0fc4318815d019a07b210ec5950cd208721d6c2fd1eb50e361c68a18823f0c0408f43ab86e627ea1d1c7550da50e5e2ca8c8e871b1d5472240bd91b202f21c5c65f10cd0e1613c840f10b902f63218f9305b102ee1c280bd017627e21c2c977018225ea1adc4a90de1087626480c10f32203c3c141bb8c32052203bc0770292004c062819b0e922c1c6f6818715c901de03b821d12a6052203bc21d002601dc100891907162bc203bc21d002601dc56b8af1072e235c1bc83ab05e2442c55a407791f6052410e81bb00ee13942e28845104216843d386b707f2004c56b8c4d041e2c121a9cc9f17de066210ec01311ce05241d1801314b2004c062858f160e0874422879511c505260098b0b002603142d4835b070a052410081f5173a2e24547834706a645f45b7850902e22e6a0a4c013018a05241d68b8912962a1c1d983b10b160e321d9c5a91282154c5b243ad8b52101436c83530aba051a1c6c4b3171905265ce80230292442c21d8b3a870b004c1ad838504022bc21c2c35b070a004c5788401071a0f3c3f388f719521b5c33a8037158d0e5e1bc80bf13510e360098ad70b521d7a1c2c38506b6004c1cb84b9028a0eb452c821d071a2bc21cbc397075b163c52c439794b22bc439a8ad6870b0d6c00980c5173a05260a483b086b7004c062853f160e16a4009838506b6239a1c2c5a9070a15741a98ae4870b08744ad8ae4870313e44d4424b8496175a1adcae506660d1c0c386d911022b5c3b584b31ea22c121a9c333030e152219cc3790f650aa620682a903750c661f390ee8607061c57042b3830e1b647a842838fb63d4211ac6d10e35089e338862c843b16942e0401f85e22aaa009c013003e1d241008e4483cb169c4484047808e04320eec6b70d8616ea00fc5b9003e07fc278801301f6)) (q (ReplayFast.packedGroup 6 0x6ec00982190c32286c1cd896d10fe20cc3d689f7142608c45038757061108663d689628187169427c80c312d906ee00988bf0432254c885824d07fe284c50d835b140d004e0dd820100262bc222dc5e70bc61bea1f8ca0d0666286a1c6c25f071a01dc30c8a1b0d06284a0dac1b519fd0e3612f8077071a283c16e89f6871b12cc50a858b05ee254c50d424d946e0e3451e420d841a0424126825e86bf0274652424d960e116c1268707157109368cd83f114b90836084825f0996093436d81eb09a60834277840d03f2322c4ce86291361093608484cb04be136436d81eb049a0d7c206ca4d14c2101c1ad435f881a0d7c4ce440d8b1a0d7c03e8abc849b103412644d98996134e8cd824c86130c2421944cb8212097c36d81eb041a26a455a85711615116e0098a16885b01dc520439f83f62972198c5a7056b356419889248213042412f8af5160e08541d084ef0b1a0bac1ff919b14ba07ec1af833515720ad4658421580ee285a084c25f021208521c0c5c309220e02084c4e5018a0e8417583ff0d96238408487e70b4e0e7c19a803514c10e7e06283a10d96042434385b908b60a7c186850109ca19dc74b421584be08541cf8219074216e42f886cb02122be42778a550b1e241a084c7490211085610a8a550b1e031457883a109de0d7c6278ab1056a2be220fc2f715f1085610a845b018908560f589a51562085445f919b1679085620f821514a9107e2b78af30b1601f44a98af887e30f9433480c10f7d0efe1ef8868873f466c06242e785d60b9c558425f957e073620f8105085a1eb436d8442820b107c08281cd0e0e2aac56787ad0b52293c19e8ac6839b1864082c41f020a0fc412f81cc856b1b2c15a41cd839a1b2c1d08ac3149e2b1c1ef84ef08362b3c2d48ca309220b841cf8844856b0efc15a43f187e22b0c5278aab051e2b1a25bc3b1159d0fc68cd841e820b0fc4561899f149e0f7c56381051efa134a1f8c4b7053e107a1e7cc7912b90c5e36883a112be0c5c3bd856f079e0fc438f820f178a409c3ba8659197512de561899f00d62aac3568ac68887293c0fc899e881b10343a69172885b2b0c0fd919b149d107e03b8a08883b117c76d429b87f21e420b5cd6902d60fbc1ce829b0ccd0f4642286f4873f1e54488435b85ce0d6a14dc6d5178a0a6c34b438d9442101c26c835a86eb0ccc51843678db213bc458405384ee014a1adc5a90cea19a48b4435789c216f21aac4c914490cd60fd8cac866307ec0bf432d8b7a0c56216884885c70f74171894685bb0f7c0fd858f05ab169c15f42c18db2048a15fc4e508710ace1fe827d8b1e0f7c260426d93e60ccc4ed424187ba147a0bfc58f06cd0116022803f025d041e11c840f07261ba43798107232618b460e817f01d603b40a08657004e024c138421f839637d438d418d831a3082104c77d12010666007800b034105de65e8d1a81ff01c40cc40d1801a225a04dc2b3105e290a045c3cd04fa09b200dc01b0136068c07f83070d960e7c22184cb11d60c5406880cf02ee35a45e286d5060e147426580c9062e022c2af82412265006e07f801b0612151407f801b22160c2404d81a318c205e456e8c6915d6318455285470d0e2c5c56683750cea0e946d7419d833a3f7a00dcaf70412026c07f82c10202087c5ca82d506ee0afc5bd8b8714fe07cc2ca82dd0d56006c3f78b7f028a3cbc19886ba857f026c16080ff0412040410f8b95057d0b565ca832c843f03fc17e827907ee004407580ed05aa0e140648027043e0a82196cb6915120cac5c742bf96120cac52f420995ee082404d82c108020cb4175833503e60afc53f83db16710cd6175873f140629fa196c32d16b1082657b809b01fe0fdc104820f161e2c2456e8acd0b220bac1ff852d2216297a104c09b01fe2edc5c38b6107fe0bac885820915510cb653a8b49065716542a742c3831a0af204dc0ff096e450c04d42c1a21603fa159c5ad0565045e2d58116850716b41ab86d9030e0a0a15fc37903e629fa15ec09d1e7d0ae61ca8fb484630f948b8422f87ca19a40608839102a1dc2115c50b121503fe07f86db15ed088607b8716806f056c01b42118bda19fc2f040ff961203fc55d42098b2a14b207fc0ff05e219a410840ff882e026c07f82210456082207fc4170136088411587490346254c1fc849b05ae0ef435b8741033603fc6298c5115ba2c4c58785ab095216440a8875c84571d247d582d714bd08860f9828e8423461458b4209882e1534425838c83870fe42d0881b045d06465218819093d06061e583d1062e0b6a04dcb0901362bda0a9c40110a104767b7810b872a064204dc22b0176026c08e810b012e0fdc8858301013a10041d4808d04122bac52f8add16260f7c18883730db20ccc0a9887f110206043e787d903860d540a282310656084c134420987520c0404e81c90396064c0c780c910ea0af410f817c823b08ac8c48aba8217047456682b90cea0ea4183809d08022bac08581c9039604ec0c980c906b604ba085c67505d6027418383a904421cbc1048b130d96042c31786d9099619ac2a882111d550ae61d4809d0d5e3ed4104cadd1626442c52f867505d60c1c1fb896d11061f14431820901c20b0c118897504e2031c32684ed0d4d08264b6887f0f2a16b409a812f09ae02cc08d87390cc6) (ReplayFast.packedGroup 6 0x294400f80e1042a051c52783ff00a5051e171814704810b8e3fa88271269051e1fe81468483182c1b98146842b13bc526918b05c50826278835683bf29643208a4c803f007c59e81df09ce169c52a858f0b8621143ca8215236209040cb8b2c83bf007c077cb3d04122cf42c781df0b4e03ba0efc25303bd09060098240865b138420e4007800e200200fc01f0882007c52a858f15622e2c33480c10a0610a2147c28f05ba2b1a15ac2dd1555082618882b4828f01fc0b3401f8412051c00f801308120f6c1968ab5155613bc1ff890e865b0c4415a828f0ab60cc20a3c209028e0c462c788ca828f004c20482b506222ad427785c5108a213c3ca87f700662abc0a3823f107d051e0198aaf080232a40a3838d05760c5633886d705c20dc43164311856a004c204828f087e0a3c17883db0b4e356411f894e856b004c173840884130c5400985b90bd20f3c0fd8b8b0b1a13bc1cf8a4f081a0cb41ff85670ad2169415a834102ce0c441b98208873f2e2c2dc85e909de19a42c6841f0952211440584af097d0c5618a839f002622cc67b88bc873f0c542dc85e900260f3c459839f17150c5654e83150026102425883f3097217fc55b833d160912e639e87950fe221142598ab512522af2259c28f12a2337a258c01308122a741734409955a2b5c1478a5087e7102478e42e7949a3c7421d83f314c1007e173801e862b2e2c54e85b90bd207ec2588a4f062a24d2258c9350b7217a4422880b0cd21e0c257c0b30ab911363fc87ba88832954558860115e10e7e52a839f21861e54214c845083f169c8ac4409908a213c3ca87f70e7a00cc5738ab710b201fc56443f3949a213c3fb803310b2294c11f8a4e87e3295439c839e879f0f3c5694255872a0954207818d004d0f3e0fd8a5086bf266c2788aa286af19242e14337814619641378f870945092e0fd8032806f0f6c01b41dd89b616f442287cf101607740ba4241a36a2c720a9c3912325047e54b8333150504161998f23006501762d28688806f0dcc0a94029908a4562009c0130b1e162c2c6802900ee27fc2598a3e8053004c2c4805d1e8a00a447f8b3c8053004c2c48f450b16163c2588a5a802700a40628077063e004c082805d0b72285c50985db09de16942de88431e5e00dc4a983f08053090401483a106bd00a602e8105063e00a410685a5039a16e42f4811f018e13d41968b8a823f047c36587491985047e02e810505c60c7c01481cd041a1694125402980ba0cdc063811f07421b2c3a48028866f0904258833682cf2b840fd8a52823f090408f805d020a090425885b902ce17a217bc44d230a101457042e385ee2be20b3c39f07420e7404e8301066e072c063816709ea1f841ab8845056a202c17180b3171619a42d7439f94b607ec5794337874202740e481cb0602196413983370442226a1abc0c7073a0e7c442882706ad0e7e65b81fb19710e762d491af05ef07ec53042e3839204bc07587f8856b0e7c57a4241a336090212dcaf1040626a212cc203133909060828b3d00b9088e57c82031361084e109899b03f62792109c1f904062a5a082c31f020a3064009416397523db2082c6db073201742dc90f9079e1b2c3ab8ced04b2330c12d8621018e1414214405d856a162443782b50b16163c2c4831f00ba08342d2810500d223fc171824102c6224c2db83170166084c1118af2848329541208a6085c7293418b8ab6856b0bdc17182b5063e017410685a5020a254c2e08845109e1e543fb885918710bde18f82e3056a017410685a5020a170442787f710b2107a171c31f00d20e8402e820d0a7a0b8a15ac31f00ba041417b861915620ffc10685a512a60b9c15a42f7957a017417b810485c723fc2bc85730eae110436587150e36195c80c87650eea19bc2fa865d08121bea111c859095e0b8a02ec069079e017208fc301073a0c4c11c87eb17fa088c01380eb04fe047a02ec0692336017208ad19b00d1017625c805d022a2af202ec4b9153a01a41f9805d155d12e654e84b909a62954178838d022a298225cc11509720a3c21d8b0a887f10fc58544d3982e01a225cc115097203ec05c91b701b646bc3ab8d56897301a43008af11e8626a202ec40500b910fe178838c87e70e841f981590971045620980690e920e84365886f022a15cc3c08746871b16a420082b48677234c211431b8b52100413e425391d2292c55a41d5817e26420acc31317fa05640dcc1d5037108562b689de80d30cec18f838d05660bf4034833b063e0e34129807702020c6c259890d09a6085218dc21508fe134a129c33b063e094c1c642b386760c7c1c682b31e9a10fc2c185790636236a159c077063e0e3419d82530d3a040415984b3121a134e5078a1b09aa2832159c5a5141e25e450682b313ed132e50989f7067a281a19dc31f071a3064265895300ee134a01bc6cb06da07441f9840f06260e2419d8e0d0c3600da269ca13141e281c50d858d09de0bc42fc44cb863e0e3460c80771426283c4fb828f140d10b655c843b16290856062821486ab03142168355140111fe2c7858d13fd04563a48114886f11fc76e43759a4a33fc2a18d1686b70dd451e43099bc2150c76d424d89de10da118cbcb04621a4434a8efa84633c0c34d8efc84333b442a18ddc83770bf413c83ef126d004e106825f071a)))) (q (q (q (ReplayFast.packedGroup 6 0xec4585400781920f8c04f84750b1e075c0fd8b8b11f22b0c41c80e101ce039409780b301be078c3c180390c0a001c227418183ae2b4c1e783bf15bd059e00c80c903ae07ec5c58ae1125a00420a1c59d116a14d209ac4070e3a0ac2086c4eb0fc2112410b88450ede146c359410989d61f84224837a819300648a180192216295446580c9021204341ed82d5149d0436188801914b20ec453083a30eee294a084c0c914a204240e6801914b21a0c20d8a608213006408683111191032600c910b14aa04d40c08a5d0dce050c52782eb1716042400c85b90b4e0fdc2898749118e405c3c2816708e2086c0c781930fde03243ea883901c20c1c0994143826a06041a88a5c8213297400c8a51028604220c0cb8b026a06041e785a509de163400c8101149e0bac3a485bd1092213c43187f70b8e086c32688c114a5060620d8018821b0bf420981bb1376043445b86630cda06040008f4a826b04d452a4133825e1114099413594c210045c584ef073a163400c85b90952303c339855310fe220c070880b0eda134422e8307013a04d409784fd016612ec2238636805319440144159870e0562123c29f062d090e5f68da084830f8c155423f881e463a11dc1f30671088e1c9823a84370f6c15a41078602041a108c59317e9083612680ba817f080c05f41bb819e06ea0f2c90d0175077603b847e83a7074c1c241db863e08320a4c1a3029101de0d18076838307e4426409983a6217a00fc0991e6a009a00cc01918c2007a0bac4f10b01054e3348bf8803f007c00c8013028e1d5c1d383ed0b9e233c20580a31eee196478c821f04de1dfc12341478eae0e9c1f681c31ede2b148af88cf08161ffc19b40a983f21d0a00fc01f00321d5c4504089811224fc145837c8113396c63b8e9c80d70c74140401f8db6006600c801f156100a637584630382128a00fc019003e022403580a9005216344d28af905e617ea035c5b90c1a1d24186806b09ce1ff2056caf3042e2bba054c0a90112007c7b780b322fa05148a8804d0026070c014801915e6085c06389a505e6051c57080ad15f20ea43068336828f028c15c40ad8cd20d1417b40a98112008c00f80290112006400981c30b4a3dbc059917d028a45442c689a515e613c410b8509018e16f4421884510923cbc41088630a461adc24d836d0e92198c1118cb7051a0bcc561824301460902044c01f22fa3dbc3078089016600a42c6801900262b4c1f0810b15c219a43c1880910263cbc3e08f470ee22be40ba8ac280532bc400cc5a700522ad4054899d09e209640098aad07b6163400f85c3109e1fdc01988cd155e2aac1ca801902ea2af200cc4010032048c64c82e1028d02a600f8029156a16340098aad22fa3dbc0a280b30c1e02242d3810b03ba2aba014c1db0052007c10d80a905e218d41ee80ad03ca0cea056c6350dde054c237823e8153007c014821103b6004c10d819507f216840e8841922fa3dbc05680a907ae0fec11fc1e519bd086e01481db0422086c00f820322a245f47b789ab028a02cc10b80c7047e028c3dd423f9ede02cc101819513460ff41b9866909de182c48987f48437004c4d082030c8103e62d480f8842f16342758449042e21142de85650ac6086a10bc80b104215aa0edc01f0052084412d89a903b6085c12787e683b70d4428981db158d085e4d4867b1615084600f86c50053007c10b80b7005105d62d0874907f21ca436386c103a208fc2098211050202a48be40298fce085c00f801300522b6c58385a107f245f43a48f6f0e5205148af80b30d6e136c2548663097e203440987d10f8205d48cb8ae9047e2b2a014c029042d0ad61fe8ccc805300a400f8f6f01660a3e3a4915f0cc616943f384db070500a62d287e7003e2c14284917d0e92051424d86b70a4620840144217851e007c07d802305c60bbc10182b50802085c3f787f30fea3cbc4318827066603a40ec86d715ca0e541fc86c9077a1c5c27c824285c70a3c65882b50fce0bbc10183dd0802356215ac2ef04061ab4585428f851e454400f428f851e008c65882b507ba27b400989b11342100408289a31ab232a447b839505c2051c4d342b5851e008c4d5825b13da32c400f81a3002645f47b78145016613bc01d85bc852310041a741c7872a071a147c01f22a2007c00981c3051d00ee178884f0fee2114410883310863cbc1ee85090a46148435b836d0cc60a4c14883b70076182c192906f06662b7a147c7e7051e32c48ac428f8fce32c442188451e5e1f541478b051622246c586428f9092218c42288211066210c797917d1ede183c05981450fce0bc4272879f0a12148c35b836d0cc6465c35286310f1509061c8892e81f3100407c423b88261ba444a40ef8cb20ea411d40538cee1e2a00fc0530b4e007c0778ab1067a2bc2117c827083d007e02985a701de004c1e78b3d0b7217a42c7801f01c22e2c0608669045e1e0c561881301d603b43ce83f10222249a113c1c9042b04ec0be40ef80a6295203fc09d0f75014e077805303f6004c204807f056a014c00981fb08120a3c03fc1fb0b1e3c7442787f7049601fc55783b1047e2af203fc1fb0b1e3c7442787f7049621143ca84c915ca01fc25941df95be318c12f405380a62cf40ef898a828f1b5c11340538622004c52882e714b2293417883110026) (ReplayFast.packedGroup 6 0x3bc053c0df01fa05d40b780a7080213e4091858d0fce091c56b41238032056409186d9053e2b420bac16f014e01f400c81d11e9a20da0b7cc5f014d05ae0868af1196e04561b281d8814f05ac27c80a7022905ae2c687e7065e2bc208ac1590b4a01f400c810d0b86210c7978be1196d029e0ac85a500fa00640538af10baa201a07ec10d1616043403e801902b216342d280df09e2170c07e8af9109e1fdc42187d505ea045456f83db087a0cea07ecbe10031029e17d80a681bf004406f40ef821a286a06fc9790032037c14f89a081bf0c7c03e801907ea16840b581750d92059406f816f0f2214dc0658fe901fa3c7c28780ef03dd05d6447816682d7006489e89a482cf04344d8403587b600d20acc01900021a72098c5a9080204c20a1cb9b0d022a42054c4f9015104460888a96826b0434008813513c9042608689f313360406084873c81cb050c086801102022814522898901ca08220a1c10d0b1e16345514135821a004454b8c811742163c0ba883080fb004403e413394b2294c27882c080fb04d40868101196201dc099807d143605640b5801880fb01f403b825f14122b1c2c686810286293c1978ac280fb01f414683110cc60a6a0acc077021a2b7c5858a1b0b1a12440a1884515f21e54197814b832e298209ac10d020232c409987e70702210c422884f1e5e1f543ca87f7026a073403e885b161504d608681df0fce050c03b81350bae28245638ac300321a0489e8a4e828704342378130826b01dc0868b0b159e286c0cb801914c244f457c83db119904ce0868c8b133e26c42eb8803110904c61ed84c082270fbc1c381b902b20c4c8298bfd0451032606489aa821b0044086411186f202fa086d16b0b72043412d84ef0e921404779410d8b721404272818882131e541e841079506065c5c4410393fa065c51b4101818a07ac00c40f3803228848db89fc81db22a44f040eb8b1e07d44a640e7856625f2072c5a50b52292204bc373012d038e1ca815b0e31037e2cf81128193038c56440b78b9e258a04bc3db173d02361e2836a8117066410a404f8a12127c22486cf102d00ee036812e807312a42a48809111900d61bc80f8802300040628077002200d450b85a5007200ec50d82a90202132a01dc00100ee284c00880c5142e1694248884510861f5479784ef105500e600080770022284c01a8a0900721a0c1548a1a8073000403b80c5142e1694509801100d2282c01a89f7092221143ca873d18c2285201ac001002201a406280770072284c50b8a0f1416169401a8a090922213c3fb8033141a442c5038291020e286a01ac001002201a403b8a0b141e0f6c0628a170b4a284c2c68034807300040088069018a01dc0ee8a13142e283c50585a5007228242658491109e1fdc0198a0d07460ec450d403980020044034807714160f6c0628a170b4a284c0ee803589de10e2014c10513f50046008830b00510046014800100ee00440f280c51426285c2d284ef0b7a210c42285471e5e1f541dc8a1a8053000403b801103ca03142dc8a13142e176c5078a150b4a13bc2de8f6f22fa442c05981450026281c147803a8023318400080770b72284c2ed8a0f00221ee48c48a06802302dc50d40018032450c00c83070001001e00c83f70f221b241ef81fb039e210c422884f0f2a1fdc78d8421028a0c8c1908327006a09d414b8c7b0fc5000601c8019000e2bc42d384e50192163c0808af90ce600042e1837f10862b843ea88a30021000601c8019000e040457c871d07ee2bc425485a70192163c0e7800115e600a4577809f009e1f942848af505722b847a3822f1109013e43f88171e8e059a014c4a90192163c0e780190212043433180b30759000601c8019000e040457c83f715e216e43c88663000200a404f80df15c210147a3855310fe038440587df026500a62dc84fd15de22ec0144039800e00e400c8101019207ec2c78f1d01ca21143ca873d011a230a01cc03900320fdc3c886630b3a1e343648101013e03240fd82790b1e3c74422884f0f2a202c3fb8c8f1e3602cc0a282a10a6e14d402784470a1e143445b82db002204c41e5893909ae0a1c125912915ad00e6064808b00320fdc06481fb0b1e139408085a70b8621143ca8c8f01660eb433188431e5e039404b814b021200e2072c3b11621022e27281fb003209e42c780350b4e0514614403587ee1b242258536805302f41968af4800f001c01a8af10952169c27280c9003216e41fb8749041e1e1457980e501ce2bd437385130116276480b8bf108e200a40c7822c81cf163c0e785090b7a339c82a40e595e62bc427e8aef0b7e31c201ac5a701920f7c0fd858f00320afc2c7825f09ca170c422879507ee1cf41078ac8800f03242c7800703b607342d280e709ca21c2003c0c90b72169c072803501ce2bc45618af90cee101c29d868301c21cdc099887f110602cc3ca880b0eda1ce400340e78b1e07ec16e84b681cb060412f403589ca169c064858f003203ac01a81fb01ca170c2ce86c907ee213c0a1872d0fee1434125855f020624e2072c5a701ce0392075caef158603cc57c40358b4e097c01a8ade81cf136c3bc40e588de0f7c0fd858f039e170c19a8843108a213c3ca87f71e361cf42108ac916220c8409a40df84f2103c0088c4901d603b408883588073)) (q (ReplayFast.packedGroup 6 0x8600c802117c2004c00381d700022cf2010c021044a0062010c007002607e400089c3000e004c00081f913be001c086801303ae000410981f9003207ac4d685a50b1e1f22009c0070052008401980130ec603ec00380350886102c05b403581f600640f58a5d11da030a009c0330052008400983490b42001c0ff8a09120a0a32019c0290042001c2dc82af000e03ec45f917d028a3dbc05991c301f616a400c8f8d02ae07ac06584f90a32321c0868af1015a16f44218f2f196e0e5400f4029804200a401986db131500ce0108029000e16e44c980010bb500a60148013002201dc4bc4029800e004445f80110b5200647c681eb13da277c344851880430434530802101be001c0ff810d0026286a010c01102cd004e89e8018800f00d400380690052163c01981590b4a004c200827d000e01a40008029002600cc0ac89a306ce26a2009c033000e01a40ac8001002601f402f8020805301f40038013005201a201ac033000e01a40ac8001002601f402f80a714aa262c0148401062204ca019c0fd0b1e001c03481590b4a0004009807d00be043458589b115f220b41c0402983a6044a003c0110052318401a8007008e00cc0328077063628aa032c58f000e0ec44e74033821a00ca023c035000e056411b8843108a1e5405480470faa3cbc0ac85a50b1e001c27c831b07722dba023c007006a056411b88450f2a02a44218f2f066601942d2858f00fa273c15d840111ee0dc4456804702fd02a608689d516e6043c5be403580523184053810d000e2a0453d8401131e13e403e82ad0b8a052c42183dd1e5e298c07488ad0d3a1b6433886be805304340a480a9006a163c01485a90b82210c797800701ce46dc18d8a1d14561a741998123145102a601a858f005216a42e080a9003201f417d83e910863cbc0ac8333108a202c3ca800705322d944e681c116cd02a601480350b1e16a42e088431e5e05641998019000e01940a1800715a501965b1831b139900d600380a714a100a60868007005200ce0a48a2e8053001c0868b81014e04340038a8102b208dc422880b0f2a210c4ea81c116f900860b589a4800f00440768c61004202a42d480ed014e001c014858f0b82210c422884f1e5e1e543fb8585006a46dc340806501e600cc50f40658d3a0ccc5194035930200cc4bf4029815203b40108007006a00a405f8065018a008a032c34700c902fe0538a8302de0752032c5a9014e27ec08280f2806b029c6698977006a264a014c69d00ca029c03b802902290196053810d029225da003c0a702b2001c032858f046e210c4228f2f0f2a0ccc098810680cb001c0ac80a7021a13e42e28843109e3cbc3fb811f07b63092003c01907ee05642d4859d014e334c2e08843108a213c79787950fee0ccc4c889d707c6331420082bb11ee108c0a283710dae1b243c882e10a6a1c5c33580070a1a1952010c0ed18c2008405485a9014e01dc0ee80bf0b8221143ca80650636040a032c077041a16a405381dd0b82213c3fb8981057623dc64c83710dae19c403240bf814e01dc0ee80f913f9008607680210032163c0ac8237108a1e54662814507ee16743648791072a1e34335853502b6143438b86530abd008603e8019059602fc00c83f7015203b42ce80e50d921e441ca878d09f2198c33585c502b6212438b88630c9a0082072c1590b52029c1a68a8e817f02a42d480a700fa334c4c983db080223dc1ca8ca91ab2011e36b867105c2011a054c0ed18c203b408880a9017e163c08680e501de1bf407585b5144e231459540eb8b1e04344c488c513b902fe0ac85a5046e211442787950fee3184053810d026a092c5c8810f13b902a608880bf0202048c075858f021a26240548a268203163c08680e501de04040b340e5814e1a7416380e4817f01f408880ed00320b2c03e80190b1e056411b88450f2a331442187d50b4a029c09a817505ea02fc19386c905f23a820bac1590b4a006403e810d087a27c2088c0ed18c204340538175140a04444cd4175814e04344cd81590ab2210c42781751e5e1fdc545803318c2047a0bac17500320fdc053810d1336167442488630d921e441ca878d06be198c335802102b646720bac07d0032029c08682cb152d05be1bc83aa81f310041ed85a900fa23dc07c8ca9062a35620a5c86b0ab1050e03e8401195219c461b412387da258403e410194362af41bc85b481fb029c0868a6081df029c0868a9713ca46d459940ed814e2a7407785a90b82210c422884f1e5e1e543fb80ed07b6100447b80f919521b5c1b8867108020f6c21180fd0666029c086806505ea09b4080899080cb10041ed842305c218b403e4047847e09142078019031a0fdc13c80651f52157c1538047054503b607780a7153a16a42e088450f2a03b407ec077014e056434e835481db029c54e80ef0b521704422879510863cbc03b833301fa03b409189fb12fe1a04519412387da01f42058c2f003103b608380ec81fb03bc03e80fd02130bfc63440fd814e2a742d485c1108a1e5442187d51e5e03b40a184f902020ee454740ef814e01dc07281590212029c54e807701ca05642d285c1108a1e54086814b1615029e03b80a681bf043457c40a7814e037c07e80ef00d20ec42c68c5f14590456086835b022a28da07ec3f900fa24ec0538a0e81df) (ReplayFast.packedGroup 6 0x1d540808f6f0ba604ac711413588020f6c063837918b21082099c05715a904c602b89d08247061c1bb8232823f15d4678411b8b32104439586c1078e198208cc2530fda26a208ac0c500f903be52b88af03c20e5c07741138afa174205cc0b9026d044638c8fe102b60d841b189c4821f13fc075410da236007a083ca9b22362cda082c1f3131500e607d84650071040e12b82d882031ccc00340e9820201f2073cbcd01ce03a468b410182f2067a07ec599000102e614280fd132a02e454c40fd91d2265207cc453168205b205fc0bf11561a3c3498f1081eb03d40d98eb11d7211e475940f59b6a36ec23c8db281e7377c75981af1a2d03be2c98baa81db1a1c78640eb8b62017a074c47d1a3d039e244843681cb039433b8a4e81cb07cc33b8ac281c729640f98af081c3037c0298e4081bf014c06bcebd035a37a2069c095027a057c63f40cb8aea4172062cbed0486340c0d38dca802f1eac83b8017001607240e283a102f9030e30e86108067166402b891d006502fe78a8f130d323be205ec6730cee2d5205dc59911fd02de3aa83bc816716cc34240ad87d604e2055c75b0631029e17f8029014e0bfc185899f0156429452780b922321a1c0298d5481571d642e9830b09420c142638c9f0153125c02b86c900222cd2053c30505fe2aaa047c1b51bb5006e25080188003000400d407d800202ea03bc00102e501d60008b0e80df16c486540699e023b4c23c8ee680cb166c7a2800680bf16643aa85cc80bb166402e404f8826424a019c0010066006a01cc001157500ce01791270b2e0b9402f402f805e16643aa85d30ba2135c27d857b00ca01b401c8033009e031c56f8b0b099a2c42027c21d176a2efc5d640338ba613ec8c48afb00662c1a01cca610072462454f4039a31200cc54c402f805e00e458a85990eaa174c2e8857b09f60194036804f018e01a455c404f8b321d542e985d10af613ec032804f16462cfc607878f0e79013e2cc87550ba617442bd84fb00ca01b40348afe807300bc2cc87550ba6174427d857b0b4601940368039009e2af4034c5bf013a01d2027c1cf16ee031c5d68baf18ce0eca01cc5990eaa174c2e8857b09f601942d1806900722adc55a8ab302aa164c339804e80db4284236902f0efe071201cc4d707ee16fc3958663023600e417e80bd013a01ae03a80c71c8900e638e8507018e2b1c01c8ac880d32ab438e85990eaa174c2e8857b09f6019426b83f70e56198c56c8ad700722b52032c6c9215e118201cc1cf0b2a00e202fc927011601fa017ca5d149a298452c85990eaa0fdc02e878d0ba61cac2f684d709f6198c3398a570322303c33988830eda218c350864d01c62a1c24f8a84800f00bc00385190b422474009402f800e146401785b10f0d00be01780070a32017c289874905ad017e000802f162e000455d91891611016e3348af0808f05dc0238eed090a3b22023c489192500de0008b00805f001c28c86e1000e146401b805f00b622648be8f6f0aae0a540ab80d3008e00ba02fc60d006d016e08c83f50dde065412a888b019607b201bc0070a321b8407a80070a3204641fa827b0ff2155c14a888b084a00dc0338119000e146413d844c808f064c0368556806f05840ab85f2805f16843c6801708d201cc0338451006e17bc0178510806f1684228878d07ea07447b486b500d61c2c38482cf04e100be36087230e4200ba003d19b000d00ce22f8ee6803f1d548a880d721fa023c02d4007806600dc87e80470066001c01b90fd0a7a0ea400f405b8b36017402683ae803f1494051865902ae07240d0806f00e22272003c033006e0e5400390fd003e0e5411c80a317a6196410f404782ca149200fc0d71e4204640658017003d00de3aa803380022b7400388250065001600080048067000402380130066006457582f5006d011e0008033002610042d68007081e0e5402d81c300be2aec17a87eb04722f4c58084f723863dbc79b802704fe02ac0238b0880bf00044de840105e200041ca840f04722f4c4f58001137a16844f785fd084e19a4276816280b70004003803300261004584855301c20ada023c15305bd00ce00080070c1a2c5a003c0070066460455f805b00664604003804709be2b5a008d181002101763aa845080b700cc4919181000e2b7a023c0332302001c4d0403580022c5a019c007233600860008adc800f001c20b83f9004200a48518923133e0bd43aa805b22be23c462e80531d5900a60008acc8043001c010803307f2428c20b80288067001c01083f92146105c01982e90eaa457c4918c5d00b623c407a873b00a635ea019c923136100a63aa915f18ba016c47882d0804300040038021135e0ba401b8aeb22a23dbc8be8b0f02ae3cdc0698abb10ae2c22010c001162e0eec4d74007800e008418f80118eb20cbc0084021800e000425e8019800226ba003c00700263dbc3aa915f18ba2694561867505da016c47880f511ba35ea003c0070031004689e8010800f44f400340198026451457c401380022bda003c32f063e14e400387590023051c87e4007800212f44fa40018022000400380130402080c4bc4001800e004c20b85b90002182400380130406000400c81eb135a3e3408689b1082e096c4f6805c8027004c0108029000e075c2dc86db0bb500a600381d712c5))) (q (q (ReplayFast.packedGroup 6 0xffc2008183030a00c4120820701520a4c05a802b00121dcc04080330d4619c47ee830108dd02a655e8aab04462aba053c59303ae009c1858307000216643aa84110e561adc1ec8f5310521e741948c0103c62ac406080e2813f000429e886d0d9200043aa808b060e19644998711072604f2045c8d1000100be01c8f1f014d009e02b800101160b9403e808b01520e4404e80011e6e0b0c15e82b9019e00bc0e380cd02c2027c8518455004e42841e283c3078e00e41288369209e049c0588703022502a61c880a9013f027c00040a9813a0e4406782b9057a02a405e8761214200e205ec2bd013a0e4406782b906160c1c0b490a100723c7c02d80a681530e441618f37015221b400040a9813a0c0432986570002033c077864d06160c1c17087550c56174c0898687017a039c26b811b0cc61a8c43087951d9a02a40328af121862b4a053cefb1dbe04c4690408b814e01f4096808a82af348476580331df5016e02d8ab0825b22e4000412b9a423b2c0888ede811700043aa80570ba61e84096812b10da07240678f6f011505462f284ac829f04740a7815114a1031e0638a4c82ab36f40d98eba82a7000400c40058eae00120a6cd0d02223a320a5ce9b02933a340858e90828f0f0c80641398146330c1d48719039203dc47a411f875209ca064c3091de102a654880b9151d029e1d4807c80f7047c03d409f8cb2027a04bc12b0ba501d646a8f9480cb019457980971622446403a409780ca2bcc1d280750eb610cc0538305156e09dc08e8057012e22e429f8ad914b62c3457383e1039e100a04bc3a50eb642940548433060a327a032c06500ea2c1404b859914b604e48938b10812f015c56c83db00ea04744d584f305ea01941e984a916220b9406f860d15ce2c3456480c9012e16ac4088a9480cb105c08e89ab00ea07dc0fe8a5b00ca285208ec11d15e642e403a411d828e015c56c807502920dcc1bc8ae7142a22e404e811d005d05260228ab7028e17745884147a28a01d209cc13908762ada09cc3df027201141e989aa8273105c0228138828b3cbc3e1830f0fc5050e71e8e2f021638aa09cc139135505062cb86cc827b116c38084110eea19bc2fa86fa822715dc089413983ee2bca09bc2191d81020623a80808067121c019413589c600ca099c483006504c62408032824711f4019411188f600ca085c4790065041e23b8032820b122401940c381863b72080c1f30245034e09d80d28037198c00d40fd8216390207cc12b1fed019607d8064800f03ec003405780ae00a207ac59b10e600fc42940ef8c26189a074c5f71fbd037e45c8001006d03460688eb4813f13ec04f81c90c0e02ec25380950441030e6f285431dfd02de09d875b0cb202dc0df83a501861bb411a8560816f02dc479875b027603dc0388719074e302205bc75b0e360e9c1c7839b016e030e14e80ad033502de0bc819d0b2e08aa039c64b00e616c47c4406d9f8204144d240698ce619dc4e540458002040427d804500d222e4817406980020fdc05b8045013a0004034911b00ae05e2034c0011172011404e80010202011407e813307ee1ca43959145024a0c1c03e80df00d2095c38680c310f20b62034c0010202011409983f709f601b4034803281bf0004080807d008a03f409983f70e5213ec03680331ff2066c0a080df079a01a4133825717cd037e080804501fa0fdc395866d000213ec0368307025229ac01982a1020e098407a811081871a1c06f8fe080db010c061404587ee000405b806d0002446c1fb80cf008a015c11380e8819f072c0cf807c811f1aa4077808e80db0004896800107ee02dc0364045860e012c067804480db03f4000810109f60fdc07c911b026216c401980570e1a322423690a100da04565fb811482671d540004131800203f448b410d838a0452085cde90356348a083c3070252097415040d191fa346a067c307019e3e740684047808e129c0194101a2ba0002077c1a9035e33ea061cf1f0186115a014c0010051039e4dc8ab081bb117c01940c7829a053c59040bb894a039c019407780e2410201ccc89006500de06e8018805300a400c8077086a1eb42a04029803201dc8cd860900720e6401484c5006d02e62248032806f15c401a4029814e325c01440338172031c01b8599006623fc56a4033817600cc52b873d18c22bf205dc0ef15aa02ec01b40ef82021e5c411803701de00cc52b849718c21adc5088aff04222bf2080c0370eb6040457180370066295c3cb87d101de01f437186b7092d040601b8033063e03bc1c786ef0e3240ec854826501d103be0779101061600dc87e80ef8eb600da019c03700661d6c05cc0b915dd00ce87e89230b3602e448e8b03006601f457780c707d6434c05686870c4a066c81e8dcc817302e45819145006d02e605c803681bb1d2400240b98b321d5409a807d219200ce3978755018e02e401981d722be126c08687750d823dbc2e990fd0252042c57186fb1c861b645cc8101020d00ce0198aef01731d5443e830b21f900ce52b80570eaa031c05c8633026601f401986bd080203bc37c80dd06de04c2077cb750e7a2eaa05cc0c710da100452b83df082e015c099807d00663d2405c84231eb203ba099c40102660cac1bc86ab17550406178810100fa248c5818135826a04ca080c0c7082e) (ReplayFast.packedGroup 6 0x403c87b10ec21154006800b08e6000c814800f000a009404f83430219003e0588455001e179c06f85148053005c05880288043005c0588020805f00040928102802f02c4094802f002e03040348033199201aa019c01700d200ca00bc075012202f4033802f025202c404a806b0f5641dc00b8114812b0244019c02f025202c46938f0100663b4a032c0651dd23b0c0198d18811304ac3488ee102323b32032c065021604c468a4075815a0252024c005012900be84080b121160004044900b0bca02bc2f18049025201d4017869b025202c484080010112422c80585e5015e027c03e81211a3e336c6c68edd1c7a06c46dd835d099e02d443d8efc8113402c2f280af0bc6409c7cb908b1f2a1d2c06080d30a1600140e883c907aa0a8c65a40759d36111c68680bd026232740448e910182152c03a409f8162044a032cd2902223b52016c0dd013d00562fb8d46800f005400387aa802b00b43a5850b018202f40328587002a115c313800b020100b603c84530f6211542f1802d017504660888d228147028c04e84fe820302f40808065001a1f1a08bc4dd09d226a2089c09d000200e47cb811e821f020434d8f00820f041c7628ec102463b22083c1071db6042c7764107820e04cc76e4005930e0012012c0250009002600480048117022c002410590ee001203dc07b000904060a0800481fb40fc002407380e6001205bc0b7000903d607a800481f721b400240f3a2620012065c0cb0009017e02f800481df0b9400240eb8f460012073c8f100090386867800481b7469400240d5a1460012069d03b000903367e6800481871da400240c18b62001205ec597000902d62d9800481671d4c00240b189f60012056c755000902a63a780048133174c00240958ba20012048c5cb000901a62e4800480cf166c00240618b32001202ec0450ee901463ad8004809b448c002403d83fa0c0a01dc0672081007e002911b003e00ec026855500790136002805d0c86469488d801f08ce079c1c58068807b001401d805d234a013488d863d09fe011a01dc00500ba17b48d2804d0b361d54625912d2236007c03e803b186200f401c870d0c761954028810f033501462ab80f300460dd40888136807b001401e805d00a201a201ec005007a469488d801f00c20e2a028c0050b36446c1fa801f186200ec8d2804d007a025402e86530bda188c3aa828508b21c6427f825d0122219c02885b101310146011819b0186062c301864f10aa3e0c0288136812b001402e865305f244b43aa80eb093a008c0cd8d49029601a422c806f81861a7c064403b800a446c00f81d3234a2cd201cc4a3007100de0378094806b3c8400240298c8600867ca800100ce00ea009c06700c64552003c00b206d00160a98005002600a417a841701f6001c01083db006e3c9c01a4095812a33fa008c005015a02a4002801100fa1f2c0cd82ff074a1a1c07040a9853a0012008c00501f6004204bc26904e2012c30a408380a603f2037cbeb1c4e06bc6e5406985f208f2032c09717b5006600c853f1345006600c875b00ca43f4054903b135a01a403780ab00f901be4d88347134101a600c90cb0af6165c1cd806f20990196032805700d200643ad80830157196409c4083a1fe0062034c0ab03ae145c0bc808301520064034834b01b634c40eb811880d301a46df40ab815200642cc8cd9092e196c30b866f06961a1a054d1190031001e00c82af0052001a036c06d00f9001e00c80070869029e749810b1d1d026e06e8ee6812b105468840899d1a1d2c748406f80de02241f3809b014e025465380d31ee620d400c40a7867e23bc067409b80de006404d80950eb633b204dc06f0da20cfa037c0190c423e5c2cb80b30136306463c868700d201f4037819b0143035c720406f803201bc310409b81560062044c08900321f2c4d840898032460403e8019219e05c43e583e700ca0a743ad90ef073614644d1842f0136102c03440879d0a1c14043402b814209841628129024a000412b8e9d011200aa050c2c5014202067658efb02163b7a027c6911e1900ae7658e5b1dbe363c2558e7a804f05347484025804a013c4a24009a1722bd42cd84b522ba13ec004802716760bc48b0802a804f46948ae84fb0e6200247b787550bb204a48af846b0cc614cc01c400992462c52000c12d00120c2c57a8001228a04b400483070102009c185842d013f2bd40f98a5c802b178c0a880151f29016e0718669149a07cc02d409799a2041466d408b8b360572018c0711fb2067a004c00900ae00c4040c0010eaa025c7b740318a7a009c0d1800100622984172808b0336294c0bc814f030e365a018c30b14aa009c5288379060e1774526402b826a44ea004c05703ae14f401381a30616000404f8179029e00240158af905ca066c1818d9680570c2c56983071562075c013811d0e3a00ac08b80e280570c2c0138ad3023a0a0c57085ad060e2ac41f281d700021d540e788bd01aa1e4c35b912b07861c74185830715620b8418083931586101c13b86750289002604f811d03ae009c0a7830700020f7c0f9832902021e543f88009155a2b4449e82e515bd002600087550b26009c194879710463d4c35b912b078a09243cc88630f7a142437f83df020207cc0538663060e0b8407d83790a5a08ec0de83b7076a)) (q (ReplayFast.packedGroup 6 0xb400a88a71b5d001607380010212000c06080b520920004073805121a20034002887b0012006400d8085001e3c1a006c00101ce102c05a8f690afe03841f5805112b243b421883c10591001600080e708160014005c011085500160738001004a030405a800b000a0144009904921de0c641c78c69078a03a40064013800201440608039000e07c400480250026066c52981871bd9004e0008051004a03048778319071e03a4046400b800603040008039000e069405a803303e20024012800b033641244aa8a52801700040288039000e06cc1c78ebe800b000406080b5000a14fc8244005800600140038001007207c403480b5006600246e186d90a7e294a004c003000e03040008039135a002400540078002005c0664005819a00060608001015a02ac0034001818215cc2bd8013003e00840118001000a01c407f80771fb23e2410585350bc617b4245870b005602fa002c013003e008c013807d000a01a400e8e44804f03042b9857b091e14c4385803c8047007c00980c10ae615ec011848f0d9214c2011c021003e004c03e80c10062000c011871b00d2045c0684023811e14bc023806917ad008600f801300fa03042b9857b0c7a1254664848d1f1214c4038870d006d007e02b8003002601f40608021003e01b40bc8023018a3f8481784930e160262011c0130182066c03880f721423e2432880ad07261c6200fc07d0ae6008c44f81e9004e007c06240278006008c02683c7078615cc0f4889f0042004c03980c1205e125401d849320b2026416f830d0081008e001801300e601f406080b50c3e31547ec904108da03c4056915f23863dbc04c80f909260b64041402180260304010861f1fb23e247c5846d0ca21c5c388806900090086009807d01820084062902f092a123c2498647000a1c5a010c0130182066c07b868b2141004e00980210006045c71a4015800603042bd80fd033e126400a40218026005a00fc00301820d4a00bc0691c89004e001806d0026015c06d89488027005c009806900fa00766f681ab1a4d005e001806d22fa00fc001807d00da004c03480170182008c05a801d006a41646f681ad0042364475f8ee70712133c00f80ec803b000c036917d00ae3dbc06d817a802f000c06085730bee130c7fc801d002d004e00180c1004602640138705002603241c9819a804f000c03e8027036606dc0d68117018236e468d84c31bc1009e75a80138006045a003c0270002030402c8cc90e31001600183a900fa001408b83a50726008c71a800300423782002c003022e03040148ef28003000404c8003000a001c00080bb07520e940098023020e010c052806304c60dc4382806f010d004e0018005000e000405d83a9020e010c0528063002601ea003c00309fe0014003902f0182000402f40058e1e001201ec0050926026201cc02500f900be338806d018600bc3398033936207c4530402f8ce6286a013c003004d00ae079866e8053032c13540278136008a012c0cd01460e9c0e481cb0006033405b84fe8013002428c4007808e001c05d4021807a259200bc89f01b2224a007c99b0db22642006c2cd1fb5002e0f88a5c800b0264000c00109fd000e00080ad0131000600080b101f5000600b80b10002000c229800b000a01fc04e83a9124e00a409d812f00d6008405482690d0e012c45b4005800a002c00b8001001a0744033889301aa041462a8473001e049412b80f5028e04fc0738048801f002c0148017020a224c88580b1000a000c2298001025e008400780968043081416980ef0d0d0036006805702f1003602b800b005202c4002800308a60034067800f8e1e01aa006c00b00fa02c400286db000600342298017000200ac13082a500b60a240638da08017002c02e80210162001400184530002003c013809d04ce0092007c00b00ba008405880ad0006114c035809d000a02c4005800308a602b402e802100d6099c0498257005e098409280171ede1b6c03e800f01423b846b18ebd005a359c69f8dfb1c1e2294716402d836636fa007c07d01ca3912005c0050016003c00280b10006114c00b802d0112027403e870f011200e40198e3f0d22390201ccebd0d223aea019c1b300721a4405080331b7d00e60d681551bce00ce01f813b01ea358a016c0050162000c2298001004e1c3c04e80259d0a01f404e80011c3606b40d98dd71b56018c01f8fd50116358a007c0011d4a013c784400b802e000424a8feb025d00160058005000200a4118400b800a02c40018453002e000404081130296050c03e810f0462002c0228f6f00b5002e05991650d0d001602e80210162000c229800d015a00140078f12800b02c4001845300020014056805d001a00840538695001500360228084800b02c4002800d0056055a006c69b016200040148148800b000411840038002000c43d80ad0cae00142f180b1001a3c4c7888b410042003e0328ee9024a133c6c9400d8002000c43d80ad0cae00142f180b1001a1a547548b410042029a006c001000621ec0568657000a178c0588f1516820084005ced702163baa002c0050d1a1a6c75640059e261a4475340038bca178c05a8003015200943a383c300c20152001c0290006251405880a901be03ac8748657007202740a1807d023a00b407180b91d81000e05a80170162) (ReplayFast.packedGroup 2 0x100c201d2000c001000601440028f0c8007000c0038001004a02d4029840b005e002400580008013000c0008007004a02d40048053069200ba004c0c1000200e400480250336001c00283a501ad00260018001000e03340288005018200e4012838f12b20c6401780d701d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29001 : (runProg 6 (evenMask 217) (s29001,get4 s29001 0) p29001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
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
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h79 h80 h84 h102 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z796,Z4915,Z796,Z796⟩,⟨(R u29 Z1557 29),Z6078,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),(R Z7411 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3883,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),Z5126,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6410,Z1828,Z1828⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z7617 u44 44) u64 64) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z356,(R (R Z4214 u15 15) u79 79),Z356,Z356⟩,⟨(R u84 Z1233 84),(R (R Z5272 u15 15) u79 79),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z6782 u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3082 124),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨(R (R Z1439 u20 20) u60 60),Z5637,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R Z7136 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z922 84),Z4955,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1629 u64 64),Z6138,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2558 113),(R Z7432 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4006,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1142,(R Z5160 u102 102),Z1142,Z1142⟩,⟨Z1867,Z6474,Z1867,Z1867⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7670 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z383,(R (R Z4251 u15 15) u79 79),Z383,Z383⟩,⟨Z1310,Z5436,Z1310,Z1310⟩,⟨(R Z2158 u44 44),(R (R Z6864 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z564 u79 79),(R (R Z4771 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1455 124),(R Z5724 u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z972 84),(R Z5023 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6238,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,Z4120,Z267,Z267⟩,⟨Z1170,(R (R Z5223 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1950,Z6562,Z1950,Z1950⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (R Z7734 u44 44) u108 108),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4384,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z5489,Z1358,Z1358⟩,⟨Z2204,(R Z6943 u80 80),Z2204,Z2204⟩,(R Z3258 u125 125)⟩,⟨⟨Z599,Z4814,Z599,Z599⟩,⟨(R u29 Z1483 29),Z5907,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1031 84),(R (R Z5072 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1789,(R (R (R Z6322 u44 44) u80 80) u108 108),Z1789,Z1789⟩,⟨(R Z2731 u125 125),(R (R Z7550 u44 44) u108 108),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z300,Z4188,Z300,Z300⟩,⟨Z1201,(R (R Z5247 u15 15) u79 79),Z1201,Z1201⟩,⟨(R u39 Z2035 39),(R (R Z6642 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z3028 124),(R (R Z7778 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z496,(R Z4595 u102 102),Z496,Z496⟩,⟨Z1402,Z5580,Z1402,Z1402⟩,⟨(R u45 Z2300 45),(R Z7072 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3319⟩,⟨⟨Z695,Z4852,Z695,Z695⟩,⟨(R u29 Z1505 29),Z6014,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z7370 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4923 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z6090,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),(R Z7415 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,Z3974,Z172,Z172⟩,⟨Z1108,Z5133,Z1108,Z1108⟩,⟨Z1837,Z6426,Z1837,Z1837⟩,⟨(R (R Z2838 u103 103) u120 120),Z7641,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z361,(R (R (R Z4219 u15 15) u79 79) u102 102),Z361,Z361⟩,⟨Z1241,(R (R (R Z5280 u15 15) u79 79) u102 102),Z1241,Z1241⟩,⟨(R u45 Z2084 45),(R Z6817 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3089 124),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z528,Z4750,Z528,Z528⟩,⟨(R u124 Z1443 124),(R Z5654 u102 102),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,Z7150,Z2329,Z2329⟩,Z3393⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨Z926,Z4979,Z926,Z926⟩,⟨Z1641,Z6154,Z1641,Z1641⟩,⟨(R u49 Z2578 49),(R Z7441 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z218,Z4050,Z218,Z218⟩,⟨Z1146,Z5186,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6494,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7681 u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z392,Z4318,Z392,Z392⟩,⟨Z1327,Z5449,Z1327,Z1327⟩,⟨(R Z2162 u44 44),(R Z6873 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z568,(R (R (R Z4775 u15 15) u79 79) u102 102),Z568,Z568⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5746,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2385 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),Z5046,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1723,Z6262,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R Z7494 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z4130,Z276,Z276⟩,⟨Z1178,(R (R Z5228 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u39 Z1987 39),Z6578,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z7748 u44 44) u108 108),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z465,Z4422,Z465,Z465⟩,⟨Z1369,Z5516,Z1369,Z1369⟩,⟨(R Z2212 u44 44),(R (R Z6975 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4820,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5939,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2469,(R Z7296 u80 80),Z2469,Z2469⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1036 84),Z5096,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1811,Z6350,Z1811,Z1811⟩,⟨(R u56 Z2750 56),Z7576,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4199 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1209,(R (R Z5252 u15 15) u79 79),Z1209,Z1209⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6654,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3032 124),(R Z7786 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z500,(R Z4604 u102 102),Z500,Z500⟩,⟨Z1408,Z5593,Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R Z7076 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3328⟩,⟨⟨(R Z719 u80 80),Z4861,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),Z6038,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R Z7379 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4927 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z6106,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),(R Z7420 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z3984 u15 15) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1118,Z5141,Z1118,Z1118⟩,⟨Z1850,Z6442,Z1850,Z1850⟩,⟨(R u56 Z2844 56),(R (R Z7653 u44 44) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z366,(R (R Z4228 u15 15) u79 79),Z366,Z366⟩,⟨(R u29 Z1255 29),(R (R Z5297 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R (R Z6832 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7836 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z546,Z4756,Z546,Z546⟩,⟨(R u84 Z1447 84),(R Z5679 u102 102),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2334 45),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,Z4991,Z936,Z936⟩,⟨(R Z1656 u80 80),Z6194,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2588 49),(R Z7455 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,(R (R Z4056 u15 15) u79 79),Z244,Z244⟩,⟨Z1152,(R (R Z5211 u15 15) u79 79),Z1152,Z1152⟩,⟨Z1936,Z6518,Z1936,Z1936⟩,⟨(R u113 Z2928 113),(R (R Z7690 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z402,Z4332,Z402,Z402⟩,⟨Z1347,Z5459,Z1347,Z1347⟩,⟨(R Z2183 u108 108),(R (R Z6910 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3232 u64 64)⟩,⟨⟨Z576,(R (R Z4783 u15 15) u79 79),Z576,Z576⟩,⟨(R u29 Z1471 29),(R Z5797 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2409 109),(R Z7247 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨(R u84 Z1022 84),(R (R Z5060 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1753,(R Z6289 u64 64),Z1753,Z1753⟩,⟨(R u124 Z2662 124),(R (R Z7524 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z287,Z4138,Z287,Z287⟩,⟨Z1184,(R (R Z5235 u15 15) u79 79),Z1184,Z1184⟩,⟨(R u39 Z1998 39),(R (R Z6602 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2988 124),(R (R Z7752 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z475,Z4494,Z475,Z475⟩,⟨Z1380,Z5536,Z1380,Z1380⟩,⟨(R Z2236 u108 108),(R (R Z7016 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4828,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),Z5974,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7313 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3856,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1040 84),(R Z5106 u102 102),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1815,Z6366,Z1815,Z1815⟩,⟨Z2787,(R Z7596 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4204 u15 15) u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u56 Z1216 56),(R (R (R Z5259 u15 15) u79 79) u102 102),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2045,Z6674,Z2045,Z2045⟩,⟨Z3037,(R (R Z7801 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z504,Z4676,Z504,Z504⟩,⟨Z1413,Z5602,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R Z7080 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3339⟩,⟨⟨Z788,(R Z4875 u102 102),Z788,Z788⟩,⟨(R u93 Z1532 93),Z6054,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2513 113),(R Z7399 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),(R (R Z4932 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1620,Z6122,Z1620,Z1620⟩,⟨(R u113 Z2554 113),(R Z7426 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3994,Z182,Z182⟩,⟨Z1131,(R Z5148 u102 102),Z1131,Z1131⟩,⟨Z1857,Z6458,Z1857,Z1857⟩,⟨(R u56 Z2852 56),(R Z7666 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z371,(R (R Z4234 u15 15) u79 79),Z371,Z371⟩,⟨(R u93 Z1292 93),Z5426,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R Z6855 u64 64),Z2145,Z2145⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z560 u79 79),Z4763,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1451,Z5711,Z1451,Z1451⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7188 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z5006,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6210,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7464 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,Z4078,Z261,Z261⟩,⟨Z1158,(R (R Z5216 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1945,Z6546,Z1945,Z1945⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7712 u44 44) u108 108),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z5474 u102 102),Z1354,Z1354⟩,⟨Z2187,(R Z6937 u80 80),Z2187,Z2187⟩,Z3237⟩,⟨⟨(R Z588 u44 44),Z4803,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1475 29),Z5842,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2435,(R (R Z7265 u44 44) u108 108),Z2435,Z2435⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z5064 u15 15) u79 79) u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1762,(R Z6302 u80 80),Z1762,Z1762⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7546 u44 44) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4156 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1197,(R (R Z5240 u15 15) u79 79),Z1197,Z1197⟩,⟨(R u39 Z2031 39),Z6618,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3018,(R Z7767 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z488,Z4536,Z488,Z488⟩,⟨Z1389,(R Z5554 u102 102),Z1389,Z1389⟩,⟨(R Z2240 u108 108),(R Z7053 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u126 Z3306 126)⟩,⟨⟨Z682,(R Z4840 u102 102),Z682,Z682⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z7341,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3575⟩⟩,⟨⟨⟨Z146,Z3875,Z146,Z146⟩,⟨(R u93 Z1070 93),Z5115,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z6386,Z1821,Z1821⟩,⟨(R u39 Z2804 39),(R (R Z7612 u44 44) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4209 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u84 Z1228 84),(R (R Z5267 u15 15) u79 79),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 Z2050 56),Z6753,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3044,(R Z7814 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z508,(R (R Z4734 u15 15) u79 79),Z508,Z508⟩,⟨Z1425,(R Z5619 u102 102),Z1425,Z1425⟩,⟨(R u109 Z2317 109),Z7099,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨Z792,Z4906,Z792,Z792⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6066,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2517 113),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z797,Z4916,Z797,Z797⟩,⟨(R u29 Z1564 29),Z6081,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),(R Z7412 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3884,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1091,Z5127,Z1091,Z1091⟩,⟨Z1830,Z6414,Z1830,Z1830⟩,⟨(R Z2835 u120 120),Z7635,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z358,(R (R Z4215 u15 15) u79 79),Z358,Z358⟩,⟨Z1235,(R (R Z5276 u15 15) u79 79),Z1235,Z1235⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z6786 u44 44) u80 80) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3083 124),(R (R Z7823 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z516,(R Z4742 u102 102),Z516,Z516⟩,⟨Z1440,Z5638,Z1440,Z1440⟩,⟨(R u109 Z2324 109),(R (R Z7138 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z923 84),(R Z4957 u102 102),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1630 u64 64),(R (R Z6142 u44 44) u108 108),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2575,(R (R Z7433 u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z187 84),Z4010,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1143,(R Z5164 u102 102),Z1143,Z1143⟩,⟨(R Z1868 u108 108),Z6478,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2863 56),(R (R Z7671 u44 44) u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z385,(R (R Z4252 u15 15) u79 79),Z385,Z385⟩,⟨Z1321,Z5437,Z1321,Z1321⟩,⟨(R Z2159 u44 44),(R (R Z6865 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u126 Z3195 126)⟩,⟨⟨Z565,(R (R Z4772 u15 15) u79 79),Z565,Z565⟩,⟨(R u84 Z1456 84),Z5732,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2382,(R Z7196 u80 80),Z2382,Z2382⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R Z5024 u102 102),Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6246,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,(R (R Z4122 u15 15) u79 79),Z268,Z268⟩,⟨Z1171,(R (R Z5224 u15 15) u79 79),Z1171,Z1171⟩,⟨(R u39 Z1982 39),(R Z6566 u64 64),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u124 Z2976 124),(R Z7740 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z455,(R Z4386 u102 102),Z455,Z455⟩,⟨Z1359,Z5494,Z1359,Z1359⟩,⟨Z2209,(R (R Z6945 u64 64) u80 80),Z2209,Z2209⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z612 u80 80),Z4815,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1484 93),Z5915,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2459 u64 64),(R Z7292 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1032 84),Z5089,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1799,(R Z6334 u80 80),Z1799,Z1799⟩,⟨Z2734,(R (R (R Z7551 u44 44) u64 64) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4194 u15 15) u79 79),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1203,(R (R Z5248 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z6646 u44 44) u108 108),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3029 124),(R (R Z7779 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z497,(R Z4596 u102 102),Z497,Z497⟩,⟨Z1405,Z5587,Z1405,Z1405⟩,⟨(R u45 Z2302 45),(R Z7073 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3320⟩,⟨⟨Z696,Z4854,Z696,Z696⟩,⟨(R u29 Z1506 29),(R Z6026 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z7376 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4924 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z6094,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3978,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1111,Z5137,Z1111,Z1111⟩,⟨Z1845,Z6430,Z1845,Z1845⟩,⟨(R Z2839 u103 103),(R Z7642 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z363,(R (R (R Z4220 u15 15) u79 79) u102 102),Z363,Z363⟩,⟨(R u84 Z1244 84),(R (R (R Z5284 u15 15) u79 79) u102 102),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u109 Z2110 109),Z6821,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3091 124),(R (R Z7828 u44 44) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z533 u15 15),(R (R Z4751 u15 15) u79 79),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u84 Z1444 84),Z5658,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2330 45),(R Z7151 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z4980,Z927,Z927⟩,⟨(R Z1653 u80 80),Z6178,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2579 49),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,(R (R Z5208 u15 15) u79 79),Z1147,Z1147⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6498,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2895 49),Z7683,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z395,Z4322,Z395,Z395⟩,⟨Z1328,Z5453,Z1328,Z1328⟩,⟨Z2171,(R Z6882 u64 64),Z2171,Z2171⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z570,(R (R Z4777 u15 15) u79 79),Z570,Z570⟩,⟨(R u29 Z1468 29),(R Z5754 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7231 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),Z5050,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1734,(R (R Z6266 u44 44) u108 108),Z1734,Z1734⟩,⟨(R u113 Z2617 113),(R (R Z7505 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z4132,Z281,Z281⟩,⟨Z1180,(R (R Z5229 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u39 Z1989 39),Z6582,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R Z7749 u44 44) u108 108),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z466,Z4426,Z466,Z466⟩,⟨Z1370,Z5520,Z1370,Z1370⟩,⟨Z2229,(R (R Z7002 u44 44) u108 108),Z2229,Z2229⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4825,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5954,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2475,(R (R (R Z7300 u44 44) u80 80) u108 108),Z2475,Z2475⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3850,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1037 84),Z5097,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1812 u103 103),Z6354,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u126 Z2769 126),(R Z7577 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z329,(R (R Z4200 u15 15) u79 79),Z329,Z329⟩,⟨(R u56 Z1210 56),(R (R Z5253 u15 15) u79 79),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2041,Z6658,Z2041,Z2041⟩,⟨(R u124 Z3033 124),(R Z7793 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z501,Z4655,Z501,Z501⟩,⟨Z1409,Z5597,Z1409,Z1409⟩,⟨(R u45 Z2306 45),(R Z7077 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3333⟩,⟨⟨(R Z720 u80 80),Z4863,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R Z6042 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),(R (R Z7381 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R (R (R Z4928 u15 15) u79 79) u102 102),Z883,Z883⟩,⟨(R u93 Z1594 93),(R Z6110 u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),(R Z7423 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3990,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1119,Z5142,Z1119,Z1119⟩,⟨Z1851,(R Z6446 u64 64),Z1851,Z1851⟩,⟨(R u56 Z2846 56),(R Z7659 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z367,(R (R Z4230 u15 15) u79 79),Z367,Z367⟩,⟨(R u93 Z1281 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3100 124),(R Z7839 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z547,Z4757,Z547,Z547⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5697,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2336 45),(R Z7162 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u20 20),(R Z4993 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1657 u80 80),Z6198,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2589 49),(R Z7456 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z4062,Z247,Z247⟩,⟨Z1153,(R (R Z5212 u15 15) u79 79),Z1153,Z1153⟩,⟨Z1937,Z6534,Z1937,Z1937⟩,⟨(R u113 Z2934 113),(R (R Z7698 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4334 u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1348,Z5463,Z1348,Z1348⟩,⟨(R Z2184 u108 108),(R Z6932 u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z577,Z4799,Z577,Z577⟩,⟨(R u29 Z1472 29),(R Z5802 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),(R (R Z7250 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3771,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1023 84),(R (R Z5061 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1759 u102 102),(R Z6291 u64 64),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7530 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z290,Z4142,Z290,Z290⟩,⟨Z1193,(R (R Z5236 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u39 Z2000 39),Z6606,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u126 Z2990 126),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z476,Z4496,Z476,Z476⟩,⟨Z1381,Z5537,Z1381,Z1381⟩,⟨(R Z2237 u108 108),(R (R Z7017 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3300⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4831,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5982,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7320,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1041 84),Z5108,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1817 u103 103),(R (R Z6374 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7598 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4206 u15 15) u79 79),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 Z1217 56),(R (R Z5261 u15 15) u79 79),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2046 56),Z6678,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3038,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z505,Z4706,Z505,Z505⟩,⟨Z1414,Z5607,Z1414,Z1414⟩,⟨(R u109 Z2313 109),(R (R Z7088 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨Z789,Z4888,Z789,Z789⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6055,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2514 113),(R Z7400 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),(R (R Z4936 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1623,Z6126,Z1623,Z1623⟩,⟨(R u113 Z2555 113),(R (R (R Z7427 u44 44) u80 80) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3996,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1134,Z5151,Z1134,Z1134⟩,⟨Z1860,Z6462,Z1860,Z1860⟩,⟨(R u56 Z2853 56),(R (R Z7667 u44 44) u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z372,(R (R Z4235 u15 15) u79 79),Z372,Z372⟩,⟨(R u93 Z1293 93),Z5430,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2146,(R (R Z6856 u44 44) u108 108),Z2146,Z2146⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R Z561 u79 79),Z4767,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1452 124),(R Z5718 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2359 109),(R Z7189 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z968 84),Z5007,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6214,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,Z4094,Z262,Z262⟩,⟨Z1160,(R (R Z5217 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1946,Z6550,Z1946,Z1946⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7713 u44 44) u108 108),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4352,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5475 u102 102),Z1355,Z1355⟩,⟨(R Z2188 u108 108),(R Z6938 u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3242⟩,⟨⟨(R Z590 u44 44),(R Z4804 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1476 29),Z5846,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2450,(R (R Z7272 u44 44) u108 108),Z2450,Z2450⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),(R (R Z5066 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1763 u102 102),(R Z6310 u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2708 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4162,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1198,(R (R Z5241 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u39 Z2032 39),(R (R Z6630 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3021 u60 60),(R (R Z7769 u44 44) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z489,(R Z4553 u102 102),Z489,Z489⟩,⟨Z1390,Z5567,Z1390,Z1390⟩,⟨(R u45 Z2297 45),(R Z7068 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z692,Z4842,Z692,Z692⟩,⟨(R u29 Z1501 29),(R (R Z6002 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),(R (R Z7346 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3578⟩⟩,⟨⟨⟨Z148,Z3880,Z148,Z148⟩,⟨(R u93 Z1076 93),Z5116,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z6391,Z1822,Z1822⟩,⟨(R u39 Z2807 39),(R (R Z7613 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z353,(R (R Z4210 u15 15) u79 79),Z353,Z353⟩,⟨Z1229,(R (R (R Z5268 u15 15) u79 79) u102 102),Z1229,Z1229⟩,⟨Z2074,(R (R Z6757 u44 44) u108 108),Z2074,Z2074⟩,⟨Z3051,(R (R Z7818 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z509,Z4736,Z509,Z509⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5620 u102 102),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z7114,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3359⟩,⟨⟨Z793,Z4909,Z793,Z793⟩,⟨Z1553,Z6070,Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R Z7407 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z802 u15 15),Z4920,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u29 Z1566 29),Z6082,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R Z7413 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3885,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1095,Z5128,Z1095,Z1095⟩,⟨Z1831,Z6418,Z1831,Z1831⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7636 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z359,(R (R Z4216 u15 15) u79 79),Z359,Z359⟩,⟨(R u84 Z1238 84),(R (R (R Z5278 u15 15) u79 79) u102 102),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6792 u64 64) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3085 124),(R (R Z7824 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z521,Z4744,Z521,Z521⟩,⟨(R u84 Z1441 84),Z5642,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2326 109),(R (R Z7145 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z924 84),Z4960,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1631 u64 64),Z6146,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2576 49),(R Z7436 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R Z4016 u102 102),Z189,Z189⟩,⟨Z1144,Z5173,Z1144,Z1144⟩,⟨(R Z1869 u108 108),Z6486,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z7672 u44 44) u64 64) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z386,Z4314,Z386,Z386⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨(R Z2160 u44 44),(R (R Z6867 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z566,(R (R Z4773 u15 15) u79 79),Z566,Z566⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5738,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2383 45),(R Z7199 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5028 u102 102),Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6254,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,(R (R Z4123 u15 15) u79 79),Z270,Z270⟩,⟨Z1172,(R (R Z5225 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u39 Z1983 39),Z6570,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u126 Z2979 126),(R (R Z7741 u44 44) u108 108),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z459,(R Z4388 u102 102),Z459,Z459⟩,⟨Z1360,Z5498,Z1360,Z1360⟩,⟨(R Z2210 u44 44),(R (R Z6952 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4816,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5923,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7294 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1034 84),Z5092,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1800,(R Z6338 u80 80),Z1800,Z1800⟩,⟨(R u56 Z2737 56),Z7567,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4196 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1204,(R (R (R Z5249 u15 15) u79 79) u102 102),Z1204,Z1204⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3030 124),(R (R Z7780 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z498,(R Z4602 u102 102),Z498,Z498⟩,⟨Z1406,(R Z5589 u102 102),Z1406,Z1406⟩,⟨(R u45 Z2303 45),(R Z7074 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3324⟩,⟨⟨Z714,Z4858,Z714,Z714⟩,⟨(R u29 Z1508 29),Z6030,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4925 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),(R Z6098 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R Z7417 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z3982 u15 15) u79 79),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1114,Z5138,Z1114,Z1114⟩,⟨Z1847,Z6434,Z1847,Z1847⟩,⟨(R u56 Z2841 56),(R (R Z7645 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z364,(R (R Z4226 u15 15) u79 79),Z364,Z364⟩,⟨(R Z1251 u120 120),(R (R Z5292 u15 15) u79 79),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2115 109),(R (R Z6822 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3093 124),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z541,Z4753,Z541,Z541⟩,⟨Z1445,(R Z5673 u102 102),Z1445,Z1445⟩,⟨(R u45 Z2331 45),(R (R Z7152 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z4982 u102 102),Z928,Z928⟩,⟨Z1654,Z6182,Z1654,Z1654⟩,⟨(R u49 Z2586 49),(R Z7449 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4054 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1148,(R (R Z5209 u15 15) u79 79),Z1148,Z1148⟩,⟨(R (R Z1920 u102 102) u103 103),Z6502,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2907 49),(R Z7684 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z398,Z4326,Z398,Z398⟩,⟨Z1330,(R Z5455 u102 102),Z1330,Z1330⟩,⟨Z2180,(R Z6886 u80 80),Z2180,Z2180⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z571,(R (R Z4778 u15 15) u79 79),Z571,Z571⟩,⟨(R u29 Z1469 29),(R Z5760 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2394 45),(R (R Z7241 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),(R (R Z5058 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1735,Z6270,Z1735,Z1735⟩,⟨Z2628,(R Z7511 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z284,Z4134,Z284,Z284⟩,⟨Z1181,(R (R Z5230 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u39 Z1994 39),Z6586,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 Z2986 124),(R (R Z7750 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z471,Z4442,Z471,Z471⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨Z2232,Z7012,Z2232,Z2232⟩,(R u126 Z3294 126)⟩,⟨⟨Z618,Z4826,Z618,Z618⟩,⟨(R u93 Z1490 93),Z5958,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u108 108),(R Z7303 u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1038 84),Z5101,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1813 u103 103),Z6358,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u126 Z2778 126),(R (R Z7581 u44 44) u108 108),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z332,(R (R Z4202 u15 15) u79 79),Z332,Z332⟩,⟨(R u56 Z1211 56),(R (R Z5257 u15 15) u79 79),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2042 56),Z6662,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3034 124),(R (R Z7797 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z502,Z4656,Z502,Z502⟩,⟨Z1410,Z5598,Z1410,Z1410⟩,⟨(R u45 Z2308 45),(R Z7078 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3335⟩,⟨⟨(R Z721 u80 80),(R Z4869 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6046,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2511 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),(R (R Z4930 u15 15) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1604 u79 79),Z6114,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2552 113),(R Z7424 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z3991,Z180,Z180⟩,⟨Z1121,Z5143,Z1121,Z1121⟩,⟨Z1854,Z6451,Z1854,Z1854⟩,⟨(R u56 Z2847 56),(R (R Z7660 u44 44) u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z369,(R (R Z4231 u15 15) u79 79),Z369,Z369⟩,⟨(R u93 Z1286 93),(R (R Z5302 u15 15) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z6847 u64 64),Z2133,Z2133⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7845 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z548,Z4758,Z548,Z548⟩,⟨(R u124 Z1449 124),Z5701,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2338 45),Z7177,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u20 20),Z5001,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1658 u80 80),Z6202,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2590 49),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z255,Z4070,Z255,Z255⟩,⟨Z1154,(R (R (R Z5213 u15 15) u79 79) u102 102),Z1154,Z1154⟩,⟨Z1940,Z6538,Z1940,Z1940⟩,⟨(R Z2942 u125 125),(R (R Z7705 u44 44) u108 108),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4336 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1349,(R Z5464 u102 102),Z1349,Z1349⟩,⟨(R Z2185 u108 108),(R Z6934 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨Z579,Z4800,Z579,Z579⟩,⟨(R u29 Z1473 29),(R Z5806 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2420 109),(R (R Z7258 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1024 84),(R (R Z5062 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1760 u102 102),(R Z6294 u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u124 Z2668 124),(R (R Z7532 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z294,Z4143,Z294,Z294⟩,⟨Z1195,(R (R Z5237 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u39 Z2001 39),Z6610,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u126 Z2991 126),(R Z7758 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z478,Z4529,Z478,Z478⟩,⟨Z1382,Z5541,Z1382,Z1382⟩,⟨(R Z2238 u108 108),(R (R Z7018 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4837,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7332,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3570⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨Z1042,Z5110,Z1042,Z1042⟩,⟨Z1818,Z6378,Z1818,Z1818⟩,⟨(R u56 Z2796 56),(R (R Z7605 u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4207 u15 15) u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u56 Z1221 56),(R (R Z5262 u15 15) u79 79),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2047 56),Z6694,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3042,(R Z7807 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z506,Z4708,Z506,Z506⟩,⟨Z1416,(R Z5608 u102 102),Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z7091,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨Z790,Z4897,Z790,Z790⟩,⟨(R u93 Z1534 93),Z6058,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),(R Z7402 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z920 84),Z4953,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1627,Z6130,Z1627,Z1627⟩,⟨(R u113 Z2556 113),(R Z7430 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3998,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1137,(R Z5158 u102 102),Z1137,Z1137⟩,⟨(R Z1865 u108 108),(R (R Z6466 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2856 56),(R (R Z7668 u44 44) u108 108),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z377,(R (R Z4236 u15 15) u79 79),Z377,Z377⟩,⟨Z1304,Z5432,Z1304,Z1304⟩,⟨Z2156,(R Z6862 u64 64),Z2156,Z2156⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z562,(R (R Z4769 u15 15) u79 79),Z562,Z562⟩,⟨(R u84 Z1453 84),(R Z5719 u102 102),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7190 u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z969 84),Z5011,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6218,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z4102,Z263,Z263⟩,⟨Z1165,(R (R Z5221 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1947,Z6554,Z1947,Z1947⟩,⟨(R Z2970 u60 60),(R (R Z7714 u44 44) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z5476 u102 102),Z1356,Z1356⟩,⟨Z2189,(R (R (R Z6939 u44 44) u80 80) u108 108),Z2189,Z2189⟩,Z3243⟩,⟨⟨(R Z591 u44 44),Z4808,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u29 Z1477 29),Z5856,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7273 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1029 84),(R (R Z5067 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1765,(R Z6314 u80 80),Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R (R Z7548 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4170,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1199,(R (R Z5242 u15 15) u79 79),Z1199,Z1199⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6634 u44 44) u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z3023 u60 60),(R (R Z7776 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z491,(R Z4556 u102 102),Z491,Z491⟩,⟨Z1393,Z5571,Z1393,Z1393⟩,⟨(R u45 Z2298 45),(R Z7069 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3317⟩,⟨⟨Z693,Z4848,Z693,Z693⟩,⟨(R u29 Z1502 29),Z6006,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R (R Z7355 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3581⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1077 93),Z5121,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,(R Z6398 u64 64),Z1824,Z1824⟩,⟨Z2828,(R (R Z7615 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z354,(R (R Z4211 u15 15) u79 79),Z354,Z354⟩,⟨Z1230,(R (R Z5270 u15 15) u79 79),Z1230,Z1230⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6768,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3079 124),(R (R Z7819 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z510,Z4738,Z510,Z510⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5624 u102 102),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),(R Z7117 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3368⟩,⟨⟨Z794,Z4910,Z794,Z794⟩,⟨(R u29 Z1554 29),Z6071,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R Z7408 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4922 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z6086,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R Z7414 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3886,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1107,(R Z5129 u102 102),Z1107,Z1107⟩,⟨Z1834,(R (R Z6422 u44 44) u108 108),Z1834,Z1834⟩,⟨(R (R Z2837 u103 103) u120 120),Z7640,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z360,(R (R (R Z4218 u15 15) u79 79) u102 102),Z360,Z360⟩,⟨(R u84 Z1239 84),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2083,(R Z6805 u64 64),Z2083,Z2083⟩,⟨(R u124 Z3087 124),(R (R Z7825 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z522,Z4746,Z522,Z522⟩,⟨Z1442,Z5646,Z1442,Z1442⟩,⟨(R (R u109 Z2328 109) u125 125),Z7148,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z925 84),Z4965,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1632 u64 64),Z6150,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2577 49),(R (R (R Z7437 u44 44) u80 80) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4030,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,Z5182,Z1145,Z1145⟩,⟨(R Z1870 u108 108),(R Z6490 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7677 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z389,Z4316,Z389,Z389⟩,⟨Z1323,Z5442,Z1323,Z1323⟩,⟨Z2161,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2161,Z2161⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z567,(R (R Z4774 u15 15) u79 79),Z567,Z567⟩,⟨(R u124 Z1458 124),Z5742,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7200 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z988,Z5042,Z988,Z988⟩,⟨Z1712,Z6258,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,(R (R Z4124 u15 15) u79 79),Z275,Z275⟩,⟨Z1173,(R (R (R Z5226 u15 15) u79 79) u102 102),Z1173,Z1173⟩,⟨(R u39 Z1984 39),(R (R Z6574 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7747 u64 64),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z460,Z4404,Z460,Z460⟩,⟨Z1368,Z5502,Z1368,Z1368⟩,⟨(R Z2211 u44 44),Z6974,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4817 u102 102),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z5935,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7295 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),(R Z5093 u102 102),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1801,(R (R Z6347 u64 64) u80 80),Z1801,Z1801⟩,⟨(R u56 Z2746 56),(R (R Z7571 u44 44) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4198 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u56 Z1205 56),(R (R Z5251 u15 15) u79 79),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z2039 39),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3031 124),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z499,(R Z4603 u102 102),Z499,Z499⟩,⟨Z1407,Z5591,Z1407,Z1407⟩,⟨(R u45 Z2304 45),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3327⟩,⟨⟨(R Z718 u80 80),(R Z4859 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),Z6034,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4926 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z6102,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R Z7419 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,(R (R Z3983 u15 15) u79 79),Z176,Z176⟩,⟨Z1116,(R Z5139 u102 102),Z1116,Z1116⟩,⟨Z1848,Z6438,Z1848,Z1848⟩,⟨(R u56 Z2843 56),(R Z7651 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z365,(R (R Z4227 u15 15) u79 79),Z365,Z365⟩,⟨Z1254,(R (R Z5293 u15 15) u79 79),Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z6828 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3096 124),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z542,Z4755,Z542,Z542⟩,⟨(R u124 Z1446 124),(R Z5675 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2333 45),(R (R Z7153 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z934,Z4990,Z934,Z934⟩,⟨(R Z1655 u80 80),Z6186,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4055 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,(R (R Z5210 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1931,(R (R Z6506 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u113 Z2921 113),(R Z7687 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4330,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1343,Z5458,Z1343,Z1343⟩,⟨Z2182,(R Z6902 u80 80),Z2182,Z2182⟩,Z3211⟩,⟨⟨Z573,(R (R Z4779 u15 15) u79 79),Z573,Z573⟩,⟨(R u29 Z1470 29),Z5773,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7244,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1021 84),(R (R Z5059 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1736,Z6278,Z1736,Z1736⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7515 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z285,Z4136,Z285,Z285⟩,⟨Z1183,(R (R Z5234 u15 15) u79 79),Z1183,Z1183⟩,⟨(R u39 Z1996 39),Z6594,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2987 124),(R (R Z7751 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z472,Z4470,Z472,Z472⟩,⟨Z1375,Z5531,Z1375,Z1375⟩,⟨Z2235,(R Z7015 u64 64),Z2235,Z2235⟩,(R u124 Z3296 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4827,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5970 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7306 u64 64) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1039 84),Z5102,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1814 u103 103),Z6362,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7590 u44 44) u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4203 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1215,(R (R Z5258 u15 15) u79 79),Z1215,Z1215⟩,⟨(R u56 Z2044 56),Z6666,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3035 124),(R (R Z7800 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z503,Z4672,Z503,Z503⟩,⟨Z1411,(R Z5599 u102 102),Z1411,Z1411⟩,⟨(R u45 Z2310 45),(R Z7079 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3337⟩,⟨⟨Z722,(R Z4871 u102 102),Z722,Z722⟩,⟨(R u93 Z1531 93),Z6050,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),(R Z7398 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u20 20),(R (R Z4931 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1606,Z6118,Z1606,Z1606⟩,⟨(R u113 Z2553 113),(R Z7425 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3992,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1128,Z5147,Z1128,Z1128⟩,⟨Z1856,Z6454,Z1856,Z1856⟩,⟨(R u56 Z2850 56),Z7663,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z370,(R (R Z4232 u15 15) u79 79),Z370,Z370⟩,⟨(R u93 Z1287 93),(R (R Z5306 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z6849 u44 44) u108 108),Z2136,Z2136⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z559 u79 79),Z4761,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1450 84),Z5710,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2356 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u20 20),(R Z5003 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6206 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R Z7462 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z256,Z4074,Z256,Z256⟩,⟨Z1155,(R (R Z5215 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1943,(R (R Z6542 u44 44) u108 108),Z1943,Z1943⟩,⟨Z2946,(R Z7711 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z405 u80 80),Z4346,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1353,Z5467,Z1353,Z1353⟩,⟨(R Z2186 u108 108),(R Z6935 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3235 u64 64)⟩,⟨⟨Z582,Z4802,Z582,Z582⟩,⟨(R u29 Z1474 29),(R Z5810 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z7261,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1025 84),(R (R Z5063 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1761 u102 102),(R Z6298 u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7539 u44 44) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4146,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1196,(R (R (R Z5238 u15 15) u79 79) u102 102),Z1196,Z1196⟩,⟨Z2030,Z6614,Z2030,Z2030⟩,⟨Z2999,(R Z7765 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z486,Z4534,Z486,Z486⟩,⟨Z1383,Z5550,Z1383,Z1383⟩,⟨(R Z2239 u108 108),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z671,Z4838,Z671,Z671⟩,⟨(R (R u93 Z1499 93) u125 125),Z5994,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2490 49),(R (R Z7336 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3572⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u29 Z1044 29),Z5114,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z6382,Z1819,Z1819⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7611 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4208 u15 15) u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R Z1222 u20 20),(R (R Z5263 u15 15) u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u56 Z2049 56),Z6723,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3043,(R Z7811 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z507,Z4733,Z507,Z507⟩,⟨Z1419,Z5616,Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R Z7094 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩,⟨⟨Z791,(R (R Z4904 u15 15) u79 79),Z791,Z791⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6062,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2516 113),(R Z7403 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z921 84),Z4954,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1628 u64 64),Z6134,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),(R Z7431 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,⟨Z1140,(R Z5159 u102 102),Z1140,Z1140⟩,⟨(R Z1866 u108 108),Z6470,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2859 56),(R (R Z7669 u44 44) u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z380,(R (R Z4250 u15 15) u79 79),Z380,Z380⟩,⟨Z1307,(R Z5434 u102 102),Z1307,Z1307⟩,⟨(R Z2157 u44 44),(R (R Z6863 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z563 u79 79),(R (R Z4770 u15 15) u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5720 u102 102),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2362 109),(R Z7191 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z971 84),(R Z5022 u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6226,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z265,Z4104,Z265,Z265⟩,⟨Z1167,(R (R Z5222 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1948,Z6558,Z1948,Z1948⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R (R Z7717 u44 44) u64 64) u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4382,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z5488,Z1357,Z1357⟩,⟨Z2203,(R Z6942 u80 80),Z2203,Z2203⟩,Z3246⟩,⟨⟨Z593,Z4812,Z593,Z593⟩,⟨(R u29 Z1481 29),Z5899,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2457 u44 44),(R (R Z7274 u44 44) u108 108),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1030 84),(R (R Z5068 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u39 Z1770 39),(R Z6318 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2719 113),(R (R Z7549 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4172,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1200,(R (R Z5246 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u39 Z2034 39),(R (R Z6638 u44 44) u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z3026 124),(R (R Z7777 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z495,Z4572,Z495,Z495⟩,⟨Z1394,Z5576,Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z7070 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3318⟩,⟨⟨Z694,(R Z4850 u102 102),Z694,Z694⟩,⟨(R u29 Z1503 29),Z6010,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2502 49),(R (R Z7363 u44 44) u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3582⟩⟩,⟨⟨⟨Z163,Z3882,Z163,Z163⟩,⟨(R u93 Z1082 93),Z5122,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z6402,Z1825,Z1825⟩,⟨Z2831,(R (R Z7616 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z355,(R (R Z4212 u15 15) u79 79),Z355,Z355⟩,⟨(R u84 Z1232 84),(R (R Z5271 u15 15) u79 79),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z6772 u44 44) u108 108),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3080 124),(R (R Z7821 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z511,Z4739,Z511,Z511⟩,⟨(R (R Z1438 u20 20) u60 60),Z5633,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z7120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3370⟩,⟨⟨Z795,(R Z4912 u102 102),Z795,Z795⟩,⟨(R u29 Z1555 29),(R (R Z6074 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29001 ok29001)
