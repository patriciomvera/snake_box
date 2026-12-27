import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s12741 : Store4 := (node (node (node (node (node (lf 57349) (lf 1062970472097415308) (lf 3408255) (lf 98960341893166)) (node (lf 46731190542357) (lf 17181712604) (lf 963880277192015939) (lf 1008916276150272072)) (node (lf 3154485291) (lf 62129722499121) (lf 8855247886883911794712) (lf 9445795906519405789222)) (node (lf 11806492703664571351088) (lf 3211553) (lf 954848888547180572) (lf 11806492703664571351088))) (node (node (lf 10000375941) (lf 12544308438262509879316) (lf 83571339976728) (lf 123153758814254)) (node (lf 7822230220957885309074) (lf 6778560549) (lf 123153758814275) (lf 107761266884616)) (node (lf 25841409253391) (lf 2023543) (lf 8855337958876459368472) (lf 1153029265336959044)) (node (lf 7822338331541218279556) (lf 3391803) (lf 8265105201110486532124) (lf 7822338331541218279556))) (node (node (lf 13490135177) (lf 761883) (lf 13691543628) (lf 117653516058678)) (node (lf 12416393353) (lf 15638257831) (lf 10201071640) (lf 129751768203276)) (node (lf 101167217803412) (lf 1711438234930348092) (lf 10469425180) (lf 101167217803412)) (node (lf 44535120437257) (lf 3408215) (lf 15033172032) (lf 44535120437257))) (node (node (lf 13758734477) (lf 761933) (lf 4496818230) (lf 954875276826345536)) (node (lf 303139) (lf 132507057873101) (lf 810731499300438040) (lf 91270471270436)) (node (lf 499763) (lf 8657969217) (lf 954848888547033116) (lf 499763)) (node (lf 1663115) (lf 3482023) (lf 900814488306368556) (lf 1663115)))) (node (node (node (lf 1335429) (lf 53331750395977) (lf 3539327) (lf 123151745204270)) (node (lf 99516071190675) (lf 106994141370981130044981282) (lf 1080976071694614604) (lf 8855446073854818779212)) (node (lf 59926403915789) (lf 141303419363505) (lf 918817891968008216) (lf 8707755012281399296048)) (node (lf 680003) (lf 3227943) (lf 85770363207708) (lf 680003))) (node (node (lf 13221666949) (lf 1098995421161226388) (lf 900805692213452828) (lf 918833285130879028)) (node (lf 14429659283) (lf 15638241445) (lf 702645107840745496) (lf 1152996279988125704)) (node (lf 35737416622125) (lf 16577880279) (lf 8855355973274968883224) (lf 135253084520516)) (node (lf 1630279) (lf 3375425) (lf 1080949680932519964) (lf 1630279))) (node (node (lf 1155085) (lf 1810643) (lf 1335422) (lf 963880277192015926)) (node (lf 1286173) (lf 16175145189) (lf 10201579544) (lf 12348489742)) (node (lf 1098979476296204436) (lf 1720445434923499630) (lf 774704900902060060) (lf 1098979476296204436)) (node (lf 128106595147913) (lf 3359067) (lf 123158993305676) (lf 128106595147913))) (node (node (lf 1215997189164187654) (lf 15101305037) (lf 131948912074806) (lf 963886874261880896)) (node (lf 1351717) (lf 132507057627309) (lf 918817891967942680) (lf 108862657576996)) (node (lf 417819) (lf 3293443) (lf 85770363060252) (lf 417819)) (node (lf 42336231399437) (lf 3449251) (lf 954857684640202796) (lf 42336231399437)))) (node (node (node (lf 1204363) (lf 5839167571) (lf 83567380447256) (lf 123151745286190)) (node (lf 117108525703317) (lf 1990887) (lf 1080980466318344259) (lf 9127026696)) (node (lf 90673421238057828838834188) (lf 2007157) (lf 83571339870232) (lf 129754184122416)) (node (lf 1728707) (lf 3457325) (lf 900805695837372444) (lf 1728707))) (node (node (lf 2617368583) (lf 1540282755446358086) (lf 1080949679992627228) (lf 1080962874132135988)) (node (lf 1761427) (lf 16443547813) (lf 7379400274593406222360) (lf 7305703363693911605260)) (node (lf 16174686381) (lf 17248985321) (lf 8265105198911463276568) (lf 129755660517446)) (node (lf 14430036103) (lf 3547567) (lf 123156845821996) (lf 14430036103))) (node (node (lf 11610988683) (lf 1810525) (lf 1008900880973979692) (lf 1008923970718318646)) (node (lf 120956816359564) (lf 16040960235) (lf 774702703086764056) (lf 15570108430)) (node (lf 1396180759429439538) (lf 2105473) (lf 7822194192156302082076) (lf 1396180759429439538)) (node (lf 1044945627757707400) (lf 3318163) (lf 131956428636256) (lf 1044945627757707400))) (node (node (lf 1147016) (lf 14832738461) (lf 117653516083264) (lf 1008923970718318656)) (node (lf 125906229502117) (lf 1080994217999302828) (lf 1080947480969199640) (lf 96768163708966)) (node (lf 4362575901) (lf 3244301) (lf 85766202376220) (lf 4362575901)) (node (lf 59928551661581) (lf 3391869) (lf 94566456229932) (lf 59928551661581)))) (node (node (node (lf 9463472261) (lf 8929188018558074372242) (lf 954846689523949592) (lf 963882476215304238)) (node (lf 117108525670533) (lf 1990819) (lf 117656200593475) (lf 13288128539)) (node (lf 1062946280693858444) (lf 16443662517) (lf 963853888912883736) (lf 107764488110136)) (node (lf 117111747322053) (lf 3522869) (lf 918820094346887196) (lf 117111747322053))) (node (node (lf 1630343) (lf 16577650887) (lf 12080930868) (lf 1008905281033994292)) (node (lf 1677893641) (lf 7449927719) (lf 8855139800492854706200) (lf 8707754992490189996044)) (node (lf 29140480991253) (lf 140753999134952) (lf 1008889887871205400) (lf 140753327095916)) (node (lf 40136939708425) (lf 3391829) (lf 15033172022) (lf 40136939708425))) (node (node (lf 11610988677) (lf 6510321693) (lf 98960543318068) (lf 963880277192015936)) (node (lf 6509797401) (lf 7584194637) (lf 7895981166252251250712) (lf 1153051255569743886)) (node (lf 35737953558553) (lf 70927023743073) (lf 85765531222044) (lf 35737953558553)) (node (lf 7181279307) (lf 3514795) (lf 1008900880973807660) (lf 7181279307))) (node (node (lf 10109185075051814354963) (lf 8523604055) (lf 131948912074816) (lf 123153758814272)) (node (lf 10847144907794593103878) (lf 16175194343) (lf 7379508360984463310872) (lf 108862791794726)) (node (lf 4094009373) (lf 3391773) (lf 1008892084880850972) (lf 4094009373)) (node (lf 1062970472097464516) (lf 3506557) (lf 8265060173910305767468) (lf 1062970472097464516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1654982) (lf 3441023) (lf 1008905279020367918)) (node (lf 46732801155093) (lf 1843420) (lf 109959619084355) (lf 7896161338824648720460)) (node (lf 26941055082509) (lf 111225898279995991998988336) (lf 810731504266543128) (lf 101166881374256)) (node (lf 565315) (lf 3178789) (lf 963856087936139292) (lf 565315))) (node (node (lf 11074117765) (lf 134704470204565) (lf 10940022812) (lf 98960341909556)) (node (lf 7822230218758660702340) (lf 15906709733) (lf 131949851967555) (lf 9445615746041636225032)) (node (lf 61026049777679) (lf 69826975031351) (lf 900803496814116888) (lf 127556503011396)) (node (lf 8412634141899923931268) (lf 3506491) (lf 963856090620674076) (lf 8412634141899923931268))) (node (node (lf 900803497552822404) (lf 778267) (lf 14362632278) (lf 123151745286198)) (node (lf 101165338624136) (lf 16040911047) (lf 112160387203096) (lf 11006148622)) (node (lf 134152768102564) (lf 1711438234393477180) (lf 10469507100) (lf 134152768102564)) (node (lf 57729259970569) (lf 3424599) (lf 16107044928) (lf 57729259970569))) (node (node (lf 95118293049477) (lf 6241755165) (lf 112155286855734) (lf 963882476215304256)) (node (lf 319523) (lf 132507057873069) (lf 83566507966488) (lf 7305703376888051138596)) (node (lf 499755) (lf 8657838145) (lf 963856087935991836) (lf 499755)) (node (lf 15772246155) (lf 3162487) (lf 1008900880973873196) (lf 15772246155)))) (node (node (node (lf 1138823) (lf 62127843418185) (lf 702645109250031640) (lf 112155286831150)) (node (lf 99516339626131) (lf 1892581) (lf 112158642372675) (lf 1008918475173527628)) (node (lf 90673421238059478307651620) (lf 141303419314353) (lf 963853888912801816) (lf 11811815472)) (node (lf 1614019) (lf 3326247) (lf 7527172387765978988572) (lf 1614019))) (node (node (lf 13221798021) (lf 1098999269653250196) (lf 918820090991370268) (lf 954862082686713908)) (node (lf 1253511) (lf 15906676933) (lf 6641530511643681980440) (lf 9445777875628221857800)) (node (lf 62125695688749) (lf 16577781975) (lf 918817895323631640) (lf 9445777908613570691140)) (node (lf 14430052551) (lf 3408193) (lf 11543248940) (lf 14430052551))) (node (node (lf 42334217805837) (lf 1810635) (lf 94562496806956) (lf 1008916274136809526)) (node (lf 1946329101) (lf 15638241481) (lf 774702701878804504) (lf 13153894414)) (node (lf 31339772796967) (lf 1720445434923499614) (lf 774704901438930972) (lf 31339772796967)) (node (lf 128106595131529) (lf 3391835) (lf 131955086458956) (lf 128106595131529))) (node (node (lf 148437156880390) (lf 15101304989) (lf 109955995164736) (lf 1008922871206674496)) (node (lf 10773348923200854310916) (lf 130307497500845) (lf 954846689523777560) (lf 8707755005684329529380)) (node (lf 1414163271698956314) (lf 3449251) (lf 810733699129049116) (lf 1414163271698956314)) (node (lf 59928820162629) (lf 3187075) (lf 963864884029161516) (lf 59928820162629)))) (node (node (node (lf 1335443) (lf 14430150867) (lf 83567380529176) (lf 131948912050222)) (node (lf 99516071190661) (lf 1892515) (lf 116556688949315) (lf 1107982273275625499)) (node (lf 90673421238059478307602444) (lf 7852679253) (lf 900803493190172696) (lf 134152230699056)) (node (lf 46734412161093) (lf 3359023) (lf 7822338307344378200092) (lf 46734412161093))) (node (node (lf 1122439) (lf 1540295950055694418) (lf 85770363232284) (lf 98964502741044)) (node (lf 1761415) (lf 15369543845) (lf 7526974227183351070744) (lf 792710505600253964)) (node (lf 16107577516) (lf 17248985273) (lf 8855401009271242670104) (lf 15570108496)) (node (lf 8486466154191170060422) (lf 3457357) (lf 15033172014) (lf 8486466154191170060422))) (node (node (lf 13758472331) (lf 6510321749) (lf 1080958479508570156) (lf 123153758814262)) (node (lf 14765236372) (lf 16040943819) (lf 7379472332187444281368) (lf 15838576654)) (node (lf 1515577) (lf 8658083953) (lf 7895981168451274506268) (lf 1515577)) (node (lf 127556839325832) (lf 3375457) (lf 15033417824) (lf 127556839325832))) (node (node (lf 1441932) (lf 1008927826794610844) (lf 123156241842240) (lf 1080981565829988416)) (node (lf 1026915284114751620) (lf 1957999) (lf 83571339804696) (lf 9076590809066900946982)) (node (lf 532541) (lf 3244303) (lf 900805692213346332) (lf 532541)) (node (lf 100344827939109294114947140) (lf 3416479) (lf 7527172396562072010796) (lf 100344827939109294114947140)))) (node (node (node (lf 10000343173) (lf 1744981) (lf 963853888912908312) (lf 1008918473160097838)) (node (lf 117110136348821) (lf 8929278100447367282850) (lf 1080987066810892384) (lf 16509747227)) (node (lf 129754184654988) (lf 16443547861) (lf 1080947480969347096) (lf 12348686392)) (node (lf 125907840344261) (lf 3424567) (lf 7896161312436369653788) (lf 125907840344261))) (node (node (lf 13356032135) (lf 135254360342726) (lf 1335350) (lf 109955995140150)) (node (lf 3825410069) (lf 7986798631) (lf 702645113209454616) (lf 9395896332)) (node (lf 64324987412517) (lf 140753864818872) (lf 1080947481909264408) (lf 9445804952201567518828)) (node (lf 57729796874311) (lf 3424597) (lf 16107044918) (lf 57729796874311))) (node (node (lf 13758472325) (lf 6241820749) (lf 963869282075697204) (lf 1008916274136809536)) (node (lf 6510092317) (lf 7584194605) (lf 8264916047727113371672) (lf 91269397528596)) (node (lf 35737953542169) (lf 70927023743041) (lf 85766202310684) (lf 35737953542169)) (node (lf 5167996939) (lf 3309923) (lf 810742495222071340) (lf 5167996939))) (node (node (lf 1220755) (lf 1843297) (lf 8456241187) (lf 131949851967552)) (node (lf 10847144912192639614982) (lf 131957436268774) (lf 7527082313574408159256) (lf 11140726822)) (node (lf 499757) (lf 3440925) (lf 85770363125788) (lf 499757)) (node (lf 990904631520952460) (lf 3539325) (lf 8265105209906579554348) (lf 990904631520952460))))) (node (node (node (node (lf 1106053) (lf 1949898) (lf 3473791) (lf 4295409710)) (node (lf 46732801187861) (lf 17181712604) (lf 963882476215304259) (lf 8265096220299510841420)) (node (lf 59926672416805) (lf 132507192107241) (lf 83567179120664) (lf 107763951239216)) (node (lf 581699) (lf 3195173) (lf 1008892084880932892) (lf 581699))) (node (node (lf 13221601413) (lf 1098999269653364932) (lf 85766403702812) (lf 900818886352879668)) (node (lf 7822230220957885309060) (lf 16443580645) (lf 85772107743256) (lf 108860778528776)) (node (lf 11142328842871013457958) (lf 65427854778423) (lf 7822338305145354944536) (lf 129755526299716)) (node (lf 8412670170696942895236) (lf 3522875) (lf 8855446047466539712540) (lf 8412670170696942895236))) (node (node (lf 1006739467) (lf 680011) (lf 15033720928) (lf 8456241206)) (node (lf 237595) (lf 16040911015) (lf 117657945423896) (lf 11140382734)) (node (lf 134152768102548) (lf 1711431637323710524) (lf 117658213859356) (lf 134152768102548)) (node (lf 57729796874249) (lf 3490135) (lf 1032256) (lf 57729796874249))) (node (node (lf 112711552966797) (lf 761885) (lf 116553870237750) (lf 1008918473160097856)) (node (lf 1351843) (lf 132507057823949) (lf 83567179055128) (lf 96768029491236)) (node (lf 499739) (lf 17248952545) (lf 1008892084880785436) (lf 499739)) (node (lf 1679437) (lf 3252619) (lf 900814488306450476) (lf 1679437)))) (node (node (node (lf 1204359) (lf 62128917192781) (lf 10939990040) (lf 116553870213166)) (node (lf 86321931657349) (lf 1925349) (lf 963886874261880899) (lf 1008923972731666518)) (node (lf 90673421184014633310388236) (lf 7986913395) (lf 1008889885857595416) (lf 1062946276331094064)) (node (lf 1630403) (lf 3375405) (lf 8265042150715703230492) (lf 1630403))) (node (node (lf 7231862348606289805445) (lf 1761367) (lf 963856087936163868) (lf 963869282075672628)) (node (lf 1761433) (lf 15906676901) (lf 702645108377616408) (lf 7305649320498383061004)) (node (lf 62126769446959) (lf 135805928259798) (lf 8265096191712208519192) (lf 13288210502)) (node (lf 13490512007) (lf 3506497) (lf 112161729380396) (lf 13490512007))) (node (node (lf 9887797121270128132100) (lf 1728715) (lf 918828892922937388) (lf 109959619084342)) (node (lf 85837127663780156267462668) (lf 16175145161) (lf 6641602569237720039448) (lf 13288128526)) (node (lf 65424767508519) (lf 1720445434923434078) (lf 774704902110019612) (lf 65424767508519)) (node (lf 127556839325892) (lf 3440987) (lf 123159530176596) (lf 127556839325892))) (node (node (lf 11879424137) (lf 14832804045) (lf 112155286855744) (lf 1080980466318344256)) (node (lf 10773348927598900822020) (lf 1080994218402152652) (lf 963853888912736280) (lf 11006509092)) (node (lf 4362575925) (lf 3514795) (lf 7822230220953321111580) (lf 4362575925)) (node (lf 44535388872717) (lf 3219847) (lf 1008900880973955116) (lf 44535388872717)))) (node (node (node (lf 7158066364012550996100) (lf 16309199059) (lf 900803493190197272) (lf 8456241198)) (node (lf 117110136316053) (lf 1990891) (lf 1008923970718318659) (lf 12348489755)) (node (lf 97318390243469) (lf 7852433461) (lf 918817891968090136) (lf 135251742343216)) (node (lf 55531042086981) (lf 3457327) (lf 7896125283639350624284) (lf 55531042086981))) (node (node (lf 11208302727) (lf 1540295950055694406) (lf 11544059948) (lf 8265042163909842763828)) (node (lf 117657945915526) (lf 9003074085041038983332) (lf 7895909108658213191704) (lf 107761535320076)) (node (lf 3691421747) (lf 16443580601) (lf 963853891597418520) (lf 15838576720)) (node (lf 44535120453701) (lf 3490125) (lf 123157382692916) (lf 44535120453701))) (node (node (lf 95118293049483) (lf 6510321741) (lf 4496818222) (lf 918844280247222336)) (node (lf 14765236364) (lf 130857723322570) (lf 7527046284777389129752) (lf 16375513102)) (node (lf 35737953558581) (lf 8658083937) (lf 774704906270769180) (lf 35737953558581)) (node (lf 127556839309448) (lf 3408225) (lf 94562295332908) (lf 127556839309448))) (node (node (lf 1441928) (lf 6510338135) (lf 123151745310784) (lf 117656200593472)) (node (lf 1026919682161262724) (lf 69826572574767) (lf 810731499434704920) (lf 101166210285606)) (node (lf 4094074925) (lf 3391763) (lf 918820090991263772) (lf 4094074925)) (node (lf 100344827939109294114947084) (lf 3441021) (lf 8265042159511796252716) (lf 100344827939109294114947084)))) (node (node (node (lf 11074084997) (lf 12544308438262509879364) (lf 1008889885857701912) (lf 1008923970718318638)) (node (lf 6641530511650192507012) (lf 7315693605) (lf 1080987068958376032) (lf 81372987424776)) (node (lf 129753983254668) (lf 16443547829) (lf 83571339952152) (lf 108864805060676)) (node (lf 125908377247941) (lf 3522871) (lf 8265096193911231774748) (lf 125908377247941))) (node (node (lf 10268778631) (lf 778333) (lf 1335360) (lf 112155286831158)) (node (lf 3825410057) (lf 16040927463) (lf 10200924184) (lf 1062926485121794060)) (node (lf 64325255864357) (lf 1711438234930479196) (lf 94568469331996) (lf 64325255864357)) (node (lf 44535120453641) (lf 3539285) (lf 13422362688) (lf 44535120453641))) (node (node (lf 11611119757) (lf 761941) (lf 1008905279020490804) (lf 1080973869248479296)) (node (lf 6510092313) (lf 62129722466349) (lf 8855211858086892765208) (lf 101165002326036)) (node (lf 12416622745) (lf 70927023611969) (lf 900805692213280796) (lf 12416622745)) (node (lf 1679563) (lf 3375473) (lf 8264952087519248678956) (lf 1679563))) (node (node (lf 1220629) (lf 8657838161) (lf 10939777088) (lf 8265060189303468556360)) (node (lf 126455045701766) (lf 1974385) (lf 7896017195049270280216) (lf 127554489745446)) (node (lf 499741) (lf 3490077) (lf 900805692213428252) (lf 499741)) (node (lf 1062962225558880396) (lf 3359103) (lf 8855446056262632734764) (lf 1062962225558880396))))) (node (node (node (node (lf 1204357) (lf 1949894) (lf 3506559) (lf 117653515976750)) (node (lf 86321931657363) (lf 2097377) (lf 1008918473160097859) (lf 8265105227498765598796)) (node (lf 59926672416781) (lf 132507192074417) (lf 900803493190090776) (lf 108863462883376)) (node (lf 614467) (lf 3227941) (lf 1080949679992602652) (lf 614467))) (node (node (lf 11074183301) (lf 1098999269653364884) (lf 85766403784732) (lf 900818886352961588)) (node (lf 1253523) (lf 15638241477) (lf 6346382606463792283672) (lf 9127460872)) (node (lf 1450033) (lf 13798700558169410289718) (lf 7896125281440327368728) (lf 134153572876356)) (node (lf 8412670172895966150788) (lf 3350935) (lf 1008892086894460956) (lf 8412670172895966150788))) (node (node (lf 13557137547) (lf 12765570287955020955674) (lf 15033172035) (lf 954873077803057206)) (node (lf 221203) (lf 15503777959) (lf 123155503644696) (lf 1107982273275625486)) (node (lf 134152566636692) (lf 14093889002893308969054) (lf 123155772080156) (lf 134152566636692)) (node (lf 110514274869385) (lf 3539287) (lf 123158724870216) (lf 110514274869385))) (node (node (lf 7527046286980775231620) (lf 15101305045) (lf 123151745310774) (lf 112158642372672)) (node (lf 1368227) (lf 132507057823917) (lf 900803493190025240) (lf 107763145932836)) (node (lf 417835) (lf 17248944352) (lf 1080949679992455196) (lf 417835)) (node (lf 44535388921925) (lf 3342711) (lf 918828887084367916) (lf 44535388921925)))) (node (node (node (lf 1335431) (lf 62128917192777) (lf 774702703288090648) (lf 117653516058670)) (node (lf 99516339658901) (lf 1876131) (lf 1008922871206674499) (lf 1080987064327864416)) (node (lf 90673421238059478307651596) (lf 135256306770130) (lf 1080947480969265176) (lf 127555160834096)) (node (lf 1663171) (lf 3391789) (lf 8855337961075482624028) (lf 1663171))) (node (node (lf 1105927) (lf 12618104422856248672326) (lf 1008892084880957468) (lf 1008905279020466228)) (node (lf 14429659271) (lf 16443547845) (lf 702645109048705048) (lf 91268860657676)) (node (lf 62126769446957) (lf 17249001705) (lf 8855392002071987912728) (lf 127556637229126)) (node (lf 15503909063) (lf 3522881) (lf 116559775957036) (lf 15503909063))) (node (node (lf 10537246859) (lf 14765670602) (lf 963864884029186092) (lf 1008918473160097846)) (node (lf 10537304204) (lf 1080992019110461640) (lf 774702702415675416) (lf 655374)) (node (lf 65424633258023) (lf 1720444884563640414) (lf 7527046286976412385308) (lf 65424633258023)) (node (lf 110514207752328) (lf 3490139) (lf 123159664394326) (lf 110514207752328))) (node (node (lf 11812307080) (lf 14832803997) (lf 116553870237760) (lf 116556688949312)) (node (lf 99517413499013) (lf 1080994218401956012) (lf 1008889885857529880) (lf 127554355527716)) (node (lf 4362575917) (lf 3547567) (lf 8264952078723155656732) (lf 4362575917)) (node (lf 59928820162573) (lf 3375485) (lf 1080958476085624876) (lf 59928820162573)))) (node (node (node (lf 2483134469) (lf 16309215443) (lf 918817891968114712) (lf 1008916274136809518)) (node (lf 99516339626117) (lf 1925283) (lf 1080981565829988419) (lf 13153894427)) (node (lf 96768634421388) (lf 16443662549) (lf 954846689523925016) (lf 9445795912016963928112)) (node (lf 46734412128261) (lf 3424565) (lf 8265060165114212745244) (lf 46734412128261))) (node (node (lf 13355786375) (lf 12618104422856248672326) (lf 1335342) (lf 8855446060660679245876)) (node (lf 1253401) (lf 7047274535) (lf 8264843990133075312664) (lf 108861046964236)) (node (lf 1482805) (lf 17248886969) (lf 8855446045267516456984) (lf 1153049056546455632)) (node (lf 57729259987013) (lf 3375445) (lf 13422362678) (lf 57729259987013))) (node (node (lf 10537246853) (lf 794717) (lf 123151745310766) (lf 954873077803057216)) (node (lf 4362313753) (lf 1941613) (lf 7822194189957278826520) (lf 16509747214)) (node (lf 31339772813337) (lf 8658083905) (lf 810733698323693596) (lf 31339772813337)) (node (lf 1663051) (lf 3490145) (lf 963864884029014060) (lf 1663051))) (node (node (lf 11812307080) (lf 8523620447) (lf 131952334995520) (lf 1080987063388209216)) (node (lf 1368103) (lf 16175194347) (lf 810731500105793560) (lf 107763280150566)) (node (lf 499765) (lf 3375389) (lf 954848888547098652) (lf 499765)) (node (lf 100344827939107644646129676) (lf 3473789) (lf 900814491930394668) (lf 100344827939107644646129676)))) (node (node (node (lf 13221568645) (lf 12544200348022960848916) (lf 1080947480969371672) (lf 117656200593454)) (node (lf 7822122132367603810436) (lf 7852564517) (lf 123156242088032) (lf 101164197019656)) (node (lf 26941189316623) (lf 16443416757) (lf 8265042148516679974936) (lf 13153992772)) (node (lf 8412670172896167502018) (lf 3359035) (lf 954848891365916700) (lf 8412670172896167502018))) (node (node (lf 10268778629) (lf 761931) (lf 13423108168) (lf 116553870213174)) (node (lf 10268876937) (lf 15638257863) (lf 10200989720) (lf 127552744914956)) (node (lf 93091568025198314593337364) (lf 1711438234930479164) (lf 98966515908636) (lf 93091568025198314593337364)) (node (lf 57729796874309) (lf 3359063) (lf 13690830912) (lf 57729796874309))) (node (node (lf 13758603405) (lf 6241820701) (lf 1080962874132160564) (lf 109959619084352)) (node (lf 158336117080088) (lf 7315497005) (lf 774702707247513624) (lf 9932767252)) (node (lf 12416614552) (lf 8657969249) (lf 918820090991198236) (lf 12416614552)) (node (lf 1925323) (lf 3408241) (lf 94562295398444) (lf 1925323))) (node (node (lf 29139004497941) (lf 12987084341976450695248) (lf 8456265792) (lf 918844283602698312)) (node (lf 126455045701766) (lf 62129722695761) (lf 8264952076524132401176) (lf 129753513033766)) (node (lf 4362575929) (lf 3522845) (lf 918820090991345692) (lf 4362575929)) (node (lf 1062970472097464460) (lf 3383707) (lf 1008900882987483180) (lf 1062970472097464460))))))
set_option maxRecDepth 524288 in
private def p12741 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1de4108823285630ac4159814085630504158814485c700e405a414f8726053a0fcc26d03f103fe07780fe842f085c1948319061d0b5617182d505351f2604b8063019d052e1f7873f0ef104860a58120874b10043bc4121829a04841d247c7806602d207fc019022d00d601a80fe8f8b09e43c6449b86c2126a3e1c4c702b216e23e0c07b0281052618f809502911efe16681d28f7b0ba408c476b8356081a0a7c14f02491276055876a87af0b6c080810a84e703a40a0424f84e6093a175c08b012e00520cdc3d7045103ce175819a804f050c0a2802701e5126e24d849d05351eee16d85f88f730984132859685ab077c16a47b78046051a3dac115028d004600880b48f430e443d4479385b21e8217bc09504510ad61eb80f3003a07520cdc19b056908fe17b82f90535079e11f81e6818f09d43a64079818e01e21edc25d0f25026e137809a84470abc11143d780560f6a0e5c1cb07ad1de613c8778850301741a240d180be0342121c2690501053e39f834d0692090c0a782488f67092c140427184e20352111c02904451ec613681dd07e51ebe019807b017e02d20e7c1ad039d1eb600e811c8f5709940be83428e570a8c1674721851e00520e8c2b700d101361b8804c813b00a404e418b831606340e842e5808a0132170c2e105ca0a6a169c2d3049d1aae05880b30029058e13b80c504b20da2089c27504ee19d2086c11302c60432351c1c1037e1aaa0e2c7210d460714395437586c20dd23d4c16f02521ea20f3c24503ce087a068c09101a11a3e12a87830d1d1ea6080810e86eb0dd41a147a784d61d1a3d2c40306951e8e1ab874886ff04ac08082dd0096043a110c22107e90d1604780ce86070834181429582f21ddc18a837f07f60d12148c29105291e861308342827304e4066479f841a09fa3cec1010256043a1a2c2df04c20d123cdc2610d1d1e6609a8797862a0e5a3cac07d043d08861dd822085cf078402342e385ce0b8c14d479382ee0c541a04233878608ca3c8c2f507bd1e3e02e80cf010e02343b9824b007a011c00a478b80b21e2a3c6c2f506991e2e028801486eb0dd41fc474983021d241a143b5876a07ca1cbc177072e0d023c4c26b0ee51e1e02e80ce8f0b02540a2478387f20f2413f430386060d323c0c76302150e5e1cb813e8eff084c112409b8136034a3bec3c3069d1dee1ba8406843b0eec10e477986460d2a3bbc17504b6012c04280cc850b099c1424775803a010a1e1c3c3080d0ed61da83f88ee7017406a477184d603523b7c2a9003a03ca07cc1c901f10ace01180f2853f00940d0413d856600ac0d340e1827a0a7c070406980620114034476d8776091a1ffc06103f90fce109824e87c30acc07a43a5874a0d221edc2b301e50f66047820184e2034a0fec1fd049608021cfc2a3073d088e11181a687af007c15381a280d3047c03443d1806e010a07cc03701f10af615e820686e70b0c0d940e38062047c035c0e306e601aa1e7c07b01690f3612682028797013c00a406980d20dcc07143b187d60a0a07cc2bf036503b61d3828281c3038407640cd818a0332071c0e301f10e761d8839c86ff0ec41bf437587b20dd21e4c3d907ad0ed61ec83b480070f4400143b387c20eca1b4c3f306d105ae1f9816a80f30fcc03c43a187fe0e82144c3db0511091e1e6824687430f241234375879e091a1b4c3cb048d05ae1d0816a80f30dd403c400386d2000a14ec26b050503f607380fc81d70a74075421985821cf207ac0e501e903ce07280f28343062c0d041a78316069a0d9c18d036506460c882188347062c0d1419f8316067a1eec18b07b91dae053801487d7092c10243a3848e05ac1d183ce874f092c101437d86fa05ac1d1c3d907450e2e1d3838a83ff07740ff43e5806a010a1dcc3f307710e7e16882ec84930ffc1cf816a8077039c01d422b817e010a114c229049208aa068c26f01a10f8e0ee820481f7038c07d438987d60f8a07dc2bb01f50a5614a82fa834b06340e381a486e70e241f28372878b06ac11d403b80760f123b4c36306ae174a3b3c1dd0405027603d809c85e30d9414342ef84ce0a0a146c2f1051a0bba3b2c10f0ec70fdc1c8c3e107211d86145828d05f503ae0708017021203aa3afc07b01451d76134828287d3062c1338269034d0e96204816b07620e921cdc15108060fa41cd42c583160abc0d3826f0446034a07dc14d01f503f6162803501f91d6e0d482028eb308741fa83bb87d20eea0d2c01f03491d5e0b9833e870f0384075437186e20e1a04fc07b013d1d56136819903f51a3e0bd82df068519de129827e87bf098416c83de814b029433c83530ced02961b083570d1d0286050800701491d4e39f83d28e7b0aa416740ff81ce03fa1fec26d03fd0fb6136824e87bb0acc01581a2870b0fb41c2439984de1cf21b8c3e506e10dbe1b78398878b0b1c07f43bf87fe0efa1c7c3f3071d0f0e1ec83c486d70dac1e1406584e20192181c3dd06050e5e1cb83e907e90f761fe83ff07b91d2e0bc874a8ea31cfc1f7437987e60de23a7c74903011d3610882328e97099416d83428e930fc41d54747811e034a3a2c09501851d0e204874183020ebe1b783ae872b0f841ca439387fe0e4a1efc30306860f7c1f8c3f307e11cfe1ff83fc80cb019406a436d86da0df239ec09101a5) (ReplayFast.packedGroup 6 0xc8c11b424388f20884213423f808201c2110c2d90f55087616c818e83e3087412341ef830e06241b441098d7a0422005c16f04410026004800a838b00240f841c3801207ba029c00900a506be00482ea80470024011419b801217f209fc0090939048e004823e8243002435540e780120b82072c009079501ae004829a802b002400a404d87620dcc101400988a610f40268449088a002414980e705320374035813f081a01740b980ad086a10dc21d832d088604a419187790d8e1a4c379840902421d02026c009087a01bc22280dd027e103405f80ce8013013417881af001101ae222835d089101360048351050e0a5c149828f05320aa424d8472808b01140264031838a1a8c39b81c30d5100260cd8009048609c409f40098012066c21c829705260a3c07380e505f60bb4018838900ba0472018c7010db21cec01882b9024601aa21cc009052e0a4c17d83b1027d0fb60248764833700242298366801304c409380e5086a10f40b7800907520fbc0c08153087211240a1831103360bc42224009886e04c421a8101087a05bc093873f0012112421d814f0ef20bcc2218205015a1ecc20680dd0889002621e8437026210d418483e308821e6c16f83f707221ea40248008869f05ec3cd82df0f010aa61b1835f08ed06be0d7834e8477095c3c183da835f0d8c1aa847c831b084c0d7823a81eb03d43b782a901ca03e415f81c9059e085c0c64215842a0fb205ac007000a02d218dc31b03f9042608486b28617055c185438782560e1a0d9c1310365108e1ac87b687af099c3bf40f5855203d2172c35f05c9042e0ba810a8243048c090418d847e06321c3c17b07ad0b460ae8784836701843de413f887a108c06d8444809b005c02683868027055409a813e801f06ac16840098526003c0098071040e002405a804103650026004800f015a06ac021469d86aa1de2244c13100e5114e14b829305e20bec1d84397826a0e5a226c27706990f7608083c585ea053a0cdc25706aa066a1bec37d0eed0e261c4845305b211321c4c2df05b6122205ec0bd0d3e02ec34e40bd817a02e436e42f780720e9a0a4c2f707ba0522005c00b000a1272113c25d06d108960948180813b089c04e822487070384186838307120c9a168c3cd07890296052836306be170a0f8c2d1058607c2360c2790efa08da16ac21104ea08c20c6c18d05a90bae0c682ea8047063401145fd831a17f224ec18d093908fe0c6823e8d57063435542e1831a0b821e5c18d0f150a6e0c6878e83e3063414d4015831a00520d1c01f006e071c0d981a50f62068a0a2c21104ba05120d0c01f034104ee160803480b704ec1d54053831a014c02d41ef831a015c1e541eb8d8207bc35d81eb0d6907be0f781f10e3d1b0639a86c103da1c923e9c20f0f730ed43c647b784ee1e32386c3550f35042608481030e191d8e3a8879a8ea70974108808302891c8602080748d471a8c0e2470982e61e4a17bc31f05ed1b8e02e80728d6305dc3db40c38082030a1a5c27706950ed63a9827e86e31c2437181090d61063e13283b50f5506360c6818f04050b960bd82db04ae0d0a075c103002e07bc075837105c9172e168876305d916fe0f585ca85ff07ac17f85ca8b7b1da42e283550b8108ee195823a86970d741a543ed83ba0fb2115c033003608aa21cc43b087a055421c443f88020fc43d5424d849a092c11243938a52137402584b8861704d41cd4221825e06020c5c155030105161ed83150441017e0a2807506160c240388057009e017c04d83eb040e034c0c6808b0072062c3ee87d9087e1f7a1bac2570f71088e0b98374828b088c03a8309028a0ccc03883e3040a07841c98066828b0514111c13100e9051639080750616081c1f58071031a16f40d685bf009e017c3ee8145051e088a2dfc3e30b7d16f63f283e3040e063403883eb06a216fc02780390fba16f406e840c8b7f08140f087d68b7b17142d585bd0b7e09dc3e9419b82f60d0204ac095063e066c0a447e58fca1c861848074887f1104104843e8317062c39081d48fcb01d409883e307d61d1c0ae80710186024c03381e104090ad604980ef028100b6077802c829305740a44223856a07541118140805700ac0d047e387560602145c28b03651f86126824b044d1f7e35387330e3e070c21f47dd85d6034a3edc25504a6198235ec10502061af23ecc02503411f5612c825504a6164a015c02b0fa9009604b8025019d05160a2814301ca0baa3ebc02100cd016e02d80148e431c840d342ab8556067a016c09300591f5601481468fa70824347427180be09c23e8c05d00ed08be13a822e8023002c008431784de1dca011c31700450ff60ee806107f91f3e3c687510f251f3609a813a8f9716e42da81550b811f0e031808d811a033a3a1c7430ef11eee0b981550f6f1d3c1ed4785863e1e1209fc16d027d1e5e0b983428bfb02ac00a413b820205d40b5410b871e05ac09d810a87e70fcc16c87ba87e70fcc2fe4397862a09740418396865309e4194476385160bea1cdc32307361de2344c117055a03d600e80f482330aa408c43e184ca02143cb431b80560f82011c31b0535008601180210281127e3e185c087e70b7c344439380421eda1a7c47306ae127a0efc1df07e504463b1811086530c8c1a7430f878608ba159c2790646)) (q (ReplayFast.packedGroup 6 0x8920c7c173031d071605880b3039a071406c8542839b070c17380cf0242006c03841c58a3a09dc1aa81c5012e032c27b823b0a2d071628a84e50a3a0d5405980b104ee0954257817d0f9e146c0d384d10f36012c16f83ef07ee1cfc1d9834d03ea0bcc0eb8204834f03942444185830a0cac00740cb84de032c02b80d4833f18a40068660812f025c027c057009d06660bc80c5026a0df2031c06301a906263b081c4830b06ac3b58187079a061208cc2a30231060e08d818305d9061e0d583a6830b0b4c17d418382360ab408b4055802a0154023416586aa199a0b1c3550c6503ce18e82c9067500ae0cf82af005503c6078831d059603ca085c2a7034d03460b2822680c7092c023405580aa018a051c2090ced00360ab8396800b003400280a280c7018c00a401384ba098434140038006004c14440038026000a05cc319063a048a04cc73505561c7a048c3f10f2e1d5c120810a811b05cc1b0812d07bd01360e1808c8027004c02680d901b606240c3841308fe09dc0b183c1015a11c41238460811f07743aa404d809a111a014c0410f7d00960cc824d03f5004e009802503e6023c04880b9005202b404c8787081d02660148201015a105c12b835504ee06240c281870e1a1a3c1f78209074210540d58698805309dc04c8029016202cc09081c305cd032e137813c813301f406580d104de026409ec04f01a9032e0c1869701950346056841881730d5404880b9039a037422c827108da034404bc0d5019e092c04b823081a3095c024805d03de112a05cc0b901ba11ba05cc257016e09dc0c4818701ba026c22c831702ee118422a844b02ae04d408083a302be1a52048c3550122116c0e6848d073202e2048c3550122121412b847101ba106c1a28281009207bc2274091812202e620d80dd08e102461ec845b039a0e64246408f83e60094009804d092a088c20e8475009a0d5c06884870172023c067804d0092017410e813c811f0134047809103ed088e0268475009a0d5c1118457045e114418b805d0ee6123c12581cd08ba1f24118c047024108be0b98357009a04a40c083ab07e21e6c1388486844701340ac8466819706240c3825d0eda060c0c480ca843b0b7c228404f809e0482068c04d01a20f640fbc48f039a11720f9c013093211fc02684a1015a037421041c782621b8a0c7c79b02521d3a012c427002610b4026842f01ba02b420540138026109c009804d085e10cc1ae8025084904f60c1818704be1e5a012c27903120614191830f0ef1004e0128399002502e602682570279004e012801304a208f412082570e8e071a009c1f300fa060c0c480b9043e0edc1de83bf06de023c03e804d031e117418a8467002611d20c7c18505a902e6026848f08ca02e42498323031d07ce06781f180ae013c09f41ef8306061c16f81f707660fdc3cd870d06c611fa0e3c04d091e071c22e41cd84ba09aa0e3c1830312061c12e831503e100960268025083a095c210804d083a071c1908355031d071e026841d030a06240e3822f078209d40c3869b06d1071e21083230821063e13a8189030a08bc1b587a481730d542494025804a02e406e835508fd009601280b903e606140c4827504620f041f880dd08de0c5c225879b04e211b205cc025009a10bc24780b9094104f613084868173013404d845d08ea0d5c1858466804b01340f780b9085e063c026827104ba009422e826b06ae11d2012c21b027a060c0c48025058a071c1db821f00fa051a0e3c279031206141df8230831f07bc0e3827904ba063a0e3c1830d2d02e60f78183043a1a5c0f7821d043608b40c281c70d32088c05c8690838f07bc10e8185038e02e612981830312061405c81cd05a9071e34c81c70d21088e01b828b034908761298279031d07ce06e842683df013425080dd08fd032e12e821e809b0a74065804d05e211e2065c75d009a032c0f7846b08da082c1438351043907be0268426831f06240c281ee809b063c06580098506092c00480ad0099063e0f9829d031e035c3ae842a83e7063c3ae8416831f0bbc0c7824305e207cc12d818f094611a41ab826b08be1e9c21880c5044602b424b426b830606241ed83150eb107ce14e818f05e207ca121c2f1092107ce21880d7083d063e0c780cb0306061c16c836104c205cc3c983f7076607cc0fb820b00921dc421442238312061c111418f86c2032c0c782430905088e13c877b0ef1063e06b8263018a032c0c4818705b2088c0c78279082a02b4240421d8306061c10e424385b2063e0c181870416063a065c75d04d60bbc1478243030606240c3828705060a741d8835104a20bcc14c8493091610cc0b9879305b20fd41fb83bb0766032c10f42998312061413c86c1069a0c8c200846307e21c22135c28f04860a0c128826904d60a4c0c1818709321214216835b05b205c43c983f701ae0ecc20d81f7052f010402480708197032c0fb4293835603b2147c28f05e2128a147c189030a0ec407682f303560bc4234849706461b020f7c1ef078208c212fc3f7076607da121c243053a109a121c25f08261d74236828706a21184064836508fe090c1f7873f0ef202b4238425f850e0d44177846f0102097c06481830312087c1dd836507ea1d74121846c839b0f041dc821e803f07840e681d3003e0482123c189030a) (q (ReplayFast.packedGroup 6 0x1cfc11a834a839b036c06e8271094906ce0f88344834b1d9c02983e3047e0dca0c4c14d018d058619181398ef20f0c063411180c20ba418d81b2819709940ba804b01961e6c1f783f904920db409c40cb85be012c088879a80b7170402d81610312032c03080650ade035c27f81cd047e02b406f419787fe069403840cb80b606242ee80cb02c209c430181730c6e15bc3a583ef01ae13fc0cb8638831305840c480650f960624065805b02c205b409386b1024e06041d583f100c2088c3d582d707fa1732111c59d04da07320c4c05b0265032e052805b8b6a170409885b10b7a05cc2d985d3024e1f2c2dc805b0d621d0c06285cd0b9e032c2a3405b8b821f2c111805b03dd05861218189024e0582121c1310b7a1f2c2d885c10b92063c2d94161848605842e44243814a17042da85c902e6056c0a7424183b20f0c194423b826205fa11bc03f027d076613c81d8844b04a42d942238b6a04d42dc41f38f9a10020bcc17906fd07360ff818787c6061c3b341978e7e04bc1ee819682ff075c01f817e831306242e4409182e6055404887e2831317042e885d3014a003c130818907de1cfc0cb877903990156055805483af029c055813f01ca0b9a0e6c0ad0b9d065e30487c5015a19420bfc0a701560596072806e82c30b642e8414f84c21d220a5c14902ba0436020874481130224049801481c317b4025858481bf0bdc1f58373074d003e26382f1001d005e16f80170f3502360a5879a802f1e841fb400f898e003c00b85290f1212cc06284e9011a14ac17785090a4e0bd429283230652099413c821108021b041b481a903ae080a00bc017098e003c28d851d0f1212bc272808d0a3201f60be82790099005e263800f0f12005c25c82630f1212e4062808d0a760bbc28782250a6614bc13c83230ef20844200840306d20dac0eb875b046d005e00784c7002e13cc1ad84c709e61e2404681cd0ea2088a00bc789002e023411284c900fa1312046c283016602c412583eb01ca08c42e587ad00e101f613c804d02c205fc1cd40178a2212b417a8171009a023413c820b0a160a4c283400f898e003c294851b09ba13c416f822502ca0fdc1c887a900921dc41c9400f898e003c28a84d109ca05ec0cb851d044a01343c88279041614641498512801f05cc1b0800f09aa13a409782db020214ac17a8509029e0e341d483ef0f520e1c0f7874b067e005c06f80e1070a0e02007c4c706c205cc3c983ef0e7e01f426f84cb05ea1f140cb83df069213641058321001e134a03ec17306c21e4c1fd83af07f20db41fb839107de0b64130812f053a002c0a981f30952138c02580cd02aa043403e827309c107ce09781010f52012c25683c50975065e0cb81f30a35065e096812b09a1004600881968473138c19184ec846b12b419184b481a3025c068423382aa12b2112c2250a3a0d8429d422586a60d5c28d422389da087e3bc84e283ef09840c4416b82ee05ac30581010bcd076e00181db01ba199a0edc277000604f41aa80dd01b2198c2bf863d0ef20c2c19184030c520dac04d874d0cc100be017877880730fac103801101a600e40d741d986461d32001c003022709ec2de40d180ba04c411780ce80f71e6c2a4400381ba000a03cc763069500be1918232800704f403d81f70446044c33d820d00061a3c2f84003822619d43228255041a09fc1ea83f107720f4c1df847b00ba0c5c06880cf0cde09140ec81db05b21e4c19e807d079e031c10f8161062600bc1928079000503461f883170cde1e4c10880d0844707dc03d8255027a09dc111820d044a09fc1e9873f08461de430242258c1e083413b82550f71088e2dd86730ef20c8c18584030c620dac04d874d0cd907de0fb80d90b1107de0fb827500f6095406c8587041a09fc1e9873f0ef215c20fbc13d01b2160a03dc5c5027a088c112811304aa071c11a80d300f61ebc1718075040e0bcc183834d0802100c20383f106d60f240fb827f06460c2c104874d0472026c3cd85e88473074c313423587d60e9c17981a9069a100420183f106d607dc1918234845f1ebc0374225822619d40e385eb0f360fbc39f834d05e60fac10380d300f60b8a111c13d022603642c480d90b0609542b8877906460c2c20184070ad60dac1e48235018e09fc0d485810412080c18f81ab059a074c3d787e0843b1e6c2a6420184720ce20fdc3550b11071600c8042834f0fc4386419f841a1a3a0cbc07300ea0064033419584ee0ed41a341658f36137209ec165027a0d8c06e80db0966025c28480cb09f602c405985250f76070c0938072809b0d4c3e7402584da0092003c007009905960f2816483130d840ca4187852206220b2c13d038a0824106827d01b603740b281870962139c04b850709f202c40598155034e063c2694187838a082409e80db01ba083400f81658a42015c25c413d827a145431e816501b215fc04b80cb033d04f60e2813d0412144c32f83550c7606ac04b80cb0c4e003432b413d838a007c0cb80d9030e083409e418780ae161a09ec57f00af061c06a8057027906ae28980d90af9007e0d582cd003e080a0cbc515041a146a0cac2d90f2d000e0cb8195000507de3cd85de83eb05640c741f3825213720ccc10103310736254822109e107160e280b1016607320e2c1c501ba036c25241ef82de) (ReplayFast.packedGroup 6 0x3cc2844039815601e427940118022000c04280290006023c09e810b016a00e43af8786821700a40558003027a071c02f80f102ea12fc25e84c901ce1302042c029015604f408584a501b6021428b4039851a09ec1b3813d015603c409282e505b60fbc38b873f025e00e2092c5330a3614ec03d85ba80f302ac03c84e88247134406d84a68217146406d84b48073019c01c40f189be1364268807b099d034e25480db09c900460858029002200a409e80d2802304f400840d384de01d43d780d280f304f405584e5099608e403c405f827a02ac276851909b2017c078850a82170c5c065c0290156032c06d84c0819700a405584a480d701ac3e840c7829200aa014c029017f075c01f805900e100e609e8038805f09e401740b984ba1e6205bc16d0315017e09e805e815702dc0ed40a380a20b9a042c085028901ee09a8155073500a6014807b01d2028c31e85df0006031405c86048147036c014c07b01d200a41cc85590a9615d42b880c7002d01ee01480ad01d201ec0018399014602ac06d85ea8157031400180db0cc6032c080860e8147154c2ca856301e2160a03dc00301461de420083f100f604d4055879b0b5502ae0018029073203a41f880ab018a05aa055c21d0afd028e001807b01d200a41cc8589018a17c433380b90c2901ee0748029073205cc001810b0ef2028c200840901b60fc41d780bf015601ea05fc0bf0a9d042e0aa80db0aaa16640c78568818f012406340f382da028a078c155031d00a60038028817304040654029805203c406d80b9015a19a205cc0f101b600a433780c5011e18ac306863f01720e92078c0290b3e02b42cd8581011e15b42a881750ac215dc073c129014705543a1402981d21f5401480db0146000c05686630bd6183c0cc86408147031413a82110146000c04281610c7a177c3bb837706f60de41d083bb07aa079c13f40a3811e199c2f882950c6500a607487d5005202b42a24029800600a40b08540805309d42cc85550af616242b4815503de0ea41d683bf07920b5413f80a3035208342c880290b5102fe0ba855f0afe15d4094818a817317a43e6863e815704a429e408f826e000a013c275004d022e172858680cf02ac28e405f83b6149a01cc1db0a31009e1af819e8043042c0e94003807200840018601015a06cc2ad86050c1e096430a805f004e184a02fc27506b2017c1da877880bf0834074860a800700e4010800304e2156c06c84e480071394001860a8043023c01080390c6218cc033842304ee101c1e4808b00be176c02a856b04b202e43cf8628817303a4045405f80be03a4314408f804200e40b1808b0476022c01080390c66176c010803901d218a4056862d0c46039c3bc408b804200e427b81db09ee09c406c856a80cf18c41ac86328043022c01380ad02ba06cc13d82d1024a03a405380c70042019c0f0820505220644127405f825604e2013c15d0366049407480c70042019c15881e1017e081402f80f30172009a045c0390116023c28e8355011e12bc1388515012e146428e812301e21342091c09b04e21f6c28a80970a32034428d850505ea0834191819481e31c341f7873f0155023e0ed827103f6095c0ed82710b1209dc09185870846100420383f107920b942a6806104fe083c2be8187011e03c40cb87668247076c13881230282050e0318580828309c42c1858904ee084401785708247076c09183e30ece0c240d880730162014a091c21707c61d9c05c812305920802055c7790a09022e01c808781b21302031c08b07c5013617983e2807300e4026806301b6001c2ab4063809a00e406e84e0800f029c05581c3000e018c0cd404d809a00e406d814080ab1e1c3b987c3010e092c02a4141814e02ac06381c30a7d031e03882e7046d013601c80db018e04f40ed8503095613ec02684fc827309dc17a82dd0605013613b8173009a140427a81c70d3a1334073c1a70801031e06d803904e2037425540398072031c07381410366052c06d85630ab215842b4832306ba04e20a0c0e701b6076c25484e909da13cc12a827506ba0504278820d04fe0f4c39f82390695050606884cb0e1a0fbc39f821e81cf02b409e40c781d209c401c80db01ba12a2045c2f903ba085409180e7033a07e201cc3630072031c06d80dd0072022c25d825702e6034404b82710a7614d4295820d04ea1e0c3c9408b81b6037401c827702e605040a1813d02a61e1c02e808b0f8e01c20a9c4b9009a12ca0a1c0650949050606884a4824b0ad40eb40c783ae024c077815d028100e61b180db007206cc0b980c70aaa04a408080ad0b4609d407485990f360b7c34783f704120e442c88297021d031e01c81b301b6031c05680950aa615440b0854a818f00e409281b301b602b42a280c705a2050a063c1530802100c1f8836b0f36031c191857482a7113434e82f30aea1e6c10383ef03520efc16a41438b2602342bb4125807203a605680a70156069201cc0db01ba049426f84bb0252040404b82710a6a14ac13a818f069e1a3c0a980e9041a14ec01c80b90285049606d80dd024a129c04b809b09b2135c0b084ce824b07340f8809b027a037409282f30071049609e8101025205bc22684010806101420483f106d60e541d7879b024a06042848527031214920f8c13d01b60374259879b07de)))) (q (q (ReplayFast.packedGroup 6 0x1d74177800f011302840af80bc810301c40408283050e04c402c811507d603b43b081ad07d203940ea83370f81020605f807100c2017403dc00f00f3008c033c0d7005101961258282808f014402381e30305017e138800e809b0134094812d034d015609480d70351014e09680b701ae0692026c12b025e02aa017c2fd0012008407480a506ce070c1468738804b00bc026808300be0094029835b005e002c17a812d02e601540c083a90e7e0d3411e818107560fc40fb874905b61d742f9405580be00940b9805306b600bc005815902b618942f082db05de191c12e834300aa0fbc04b873f0f8a192202fc02500be05642db405f805e1e24012805306b6002c096805f02e606041d583f103ee1d742c5405f81ae0092029c02f004a014c3c48591009a035c291405380ca16442fb80530c9a0094026826500bd019613885f700a61934012867f009a098402fc04b0a45014e1b08025805e002c32f82f505fa019405880b3004a09a40c3805303fd009601782fd0cbe002c17a805f0a2601941778657053a15f4040828706a2195412d8283004a0ec4125817d07ee0fe42e5839106da05e406685e500920474038801d0461019631d865904820bbc32b405f805e18ec005865f05ea02b432c832908020e3c00380bf01d215f42f281790ca901560ac80d70ae50136056806b005f00bc02f404b85b605ec097807a805f00bc0cc804b01e2058c0968055009a040416d809100ce06cc138813d03ea01e202ac04b01e2058c0b9812d033200bc3b9806500aa094403c813d05b201ee0ac8748809705f40cc802f02c604b4025804d0e960fbc1ee807a8097058c01080d7027900be1b08162804b1954110857c8017002c01282ef0c1900960058025053a0bbc2b080d709d5002e0128083009600bc00582fd053a1d740c280d70436157c2ae82d90326082c04c400b804a187c276835b0112158c3c485d70126002c1d5827107e207dc30c409382b2181a044c02501ae13b2017c025005e020e3ae800e805f012c01780d7053a15a2017c04b06c2084401780d7053a1562025c28706a2020c302861500960acc307404b8eba182c12e802509ca0bf404b855b02fa020411083f906da0334024804b05060ec42ea80710496172c3d682308107185401284e50c02020c302815706a602e2012c2fd015a0092035c0df050500fe06b853c805b14f406b8111050e0d942f7402782f60d0c3a5825d01b500160918005022100860bf803f004e03a4051805b005a04340618089012606b401081ce805b03a401f805b018e075c02c802c807f00fc0eb40278152071c0ae806b004d02a605780c10152039403b81c782ba016a0a6c1730e9103ee085835701e500060a6830d07060c9c00083e7071603ea08dc6890235000e001822480b7000c02d400f8006003a070c00301c1070e00183f28363000c24f41ab800619420d4c00309b5069e00185d8834b000c277419f800618220cec0030af1066e001864e8333000c32541978006190a0cac0030ca506460018684831b000c296418b800619aa0c4c0030bf505d600185a082e3000c343416f800619c20b6c0030d1905ae001866482c7000c32d4161800613fa0a9c0030c5d052e00185308293000c2864145800614e20a1c0030a6d050600184b6827b000c28f41398006178a09bc0030bf104a600185ec824b000c26341238006173a089c0030b65044600185b08217000c2c240f38006169a078c0030b19039e001859681bb000c2b740db8006167206cc0030b99035600185c881a7000c2e840cb8006171a062c0030c3502de0018564816b000c30e40ab8006184204ec0030b49023e00186788117000c345408780061882042c0030bfd01ee001868080f3000c33e4067800618d202fc0030c2d013600185f4804f009c0114039800617ec2ec87c50bfd00a60018546804f00a4013800301d21722014c003004e00a4131817100b605fc3e580310ba6000c1ab803905be08943a44039800617ec03d85e28063000c2da40298006151c013c2f1004b02fc14180df02661c82011c0030b81005e00180310b8d00461ab8742800b000c2dc85d3011a1722001c113000a004400183a90e7e013422640038006036c00b80dd004e12a404784ab004612b4089800503de02dc091812d022212e2008c113000a009c00180dd01b609c425d4003804e021c00b855b002e009c047856b0226001425780250006160c2b8800d00221602012c017004e023c2b581770b1209dc089800504ae161c3c6840107e2022c1ed83410a9a16041888061004a1f4c0d540178226005a013c1130051008e0ad8232802309b40ef818d0426008c04e40038006005c00880d901ba1d4c0a180048023000c008801784e20012008c02902ee034c0088123002e031406d850503e6019a00bc4af0976039c2564011800a04c40308072800b000c00b80cb002200e40938029027a02ac002802700f2149a013c029015604f402f8125004e03c2002c029011e04f43c38005079d00e600b80cb00220c5c09940178022000c0658017005202ac0988127027a12f426184c5005202ac047813d016a00e43af817502021e6c16f83ed019d005e0088003002e032a01cc4df09a203cc2674017805202ac093813100be01e401c826f027a035402480f1002e130203cc52b0a2a) (ReplayFast.packedGroup 6 0x1bba020c0590e450016020800480bb0134373405980b21bda02dc7230dde1b44022c1ed0089016602682b700d21b2a02ac6bb0e661c2c36781d10df5005e35a804d0d7d002600b80090d4200e4352404b801a03e403a4009802e012c004871c80830cc402a403d80a6010c020803d015a0dca024c7070e1600e4382403f807e1c7c38e80490e4500fe02c872d007e1cca02cc039009a1cba02bc6ed00721ba2002c285000901561eb800480a70ec4002405184ce0012027c2870009011e1348004808703b4002402d8586068a014c75d0009008e041800480430bc4002401d85de001200ac283000b005401080150b7a02b40748004802b008c001802901ae0492001c29d000500462d6801d0b5d001e00680748007015c011800704e2003c0168003002a0044069402d805a035408881130b7a063a015c0270056006401b8043004e02b407c402b801a01ca013c7350e4a00e4398401f801a01da00bc71f0d4e011c396400d803e005c1b2800c802f0a1c0064013853e068403b400d80a216f402d8017024e004c006816b02520b7c3cd801507ee02ac06983910202043c01381b30021003600680510b7a005c0d880ad0009003600b8013009e09742de8127029a014c16f8139005600340c4405381aa0146074827100f20492027c00d00b6013c04d80d8809f005c02d804f012a0362027c023009e052406b819c809f049c2de8017002606c4027814b01ae05d2027c74301e6035c0a2400983820022026c1bf0011012e0de8008809306ec00440478372002201fc1b7001100e60da800880670a1c0064031860a0e7a005c00b0029000e0018110805f0c042df402586e2009435681050d71009608181070dd500760c98009819600bc004801d053a0092004c009019500be17880ca805b008c0ad8030804f03840b5401181a2004c1388011032e066c09c819504c20b7c1ab81b10e910046068801303620042009c17302f604a2008c09704e2034404d80c9008e004c013816b0022022a013c09704e2034404d80c9008e004c016876904c2062c094808f004e084416f81d906460f041e3838f07720e740a8816702d2043c113804903d21e54067402d805600e4094402b84c21d243a182df0109004e0b781710312004c0b6817302b20b7c3d14027801a05bc13c808e803f005c099400185760002006c02700b600ac0168023004e016c056802f001a007c052400d802a003400781410292050c0318155026a0f840c6400d802a035c04e819d01ce003403180da805f037406b8160805b008c013805b015a0794007802b005a035c06e402d804e016c01180ad03ca003c015802d01ae03ea016c0ad03ca003c011802701ae056c02d802b002a01cc05b80b1016603940c7802c8057013c03940278046025c03380ad0249007e00f80ad00ea01cc05981c4802b00540138129006600ac017810b04e2025c0b5816f032e00e6046808e805f00ac0138015025205ec055804d0e960fbc04783dd032d00ae17e80a4804f0d8401c803f004e00ac3a580d707de1cfc017814b0f8a0512017c02b05b600fc0b98361004e1d2c1fb83910f3a012411f802e8057009c064803906c2005417e802b01ae070c07481a8804f0bf400a804d00660d8401f805105b600e40b9804b02ea0674079874307ba05641f78141012a009a025c03304e2026c025825d04c20642025c0330366011c17e8015009a0d8401f805105b600e40b9834300960fbc0d5873f0f8a0652028c1730a7a04e40d98271008e070c09b8159029d011e02f8140807f0d840198015034e00fc05b81b304e2069406282610096067a01fc039016a00540d383610e960fbc39f819f0ef2021a01cc03f007200cc04b836101ae0674025825d06ea1ec406d403f807200cc056809706c205cc00a804d028206943a583ef02920f740a24039815a00540d48033002a025c01f40338066016c00a804d05fa0d9c05280e904e2061c38b82db00aa14f2019c2fd002a01340e1828d00b61c4200ac01500c2015c1ba82fd014a005c010800f00ca05ac0a9810b044205dc03f83f906da0334024811b00dd005600a80a3002e02c4059812101fe059200ac06100ae00cc00a805100b204fc007805301ae00e40354033815605ac047816f00fa042a00ac05705fa01840198015014e01ea019c01701de045a00ac017008e01bc019801480af01b402e8787002e015c115806e80db01743c38017045d01ae1ba836102e61d2416c80d701cd019606b836102e60dd405b80e701ba04b416c815b0e910186030801700e500e60ac819c805700e421f853c804b00942c780d70cb900760128520802f04c400b806d00561d7403280ed07620bbc16182f300d6172c3b081a3023a007411881eb0cc218f433382410cc501ae00b802b07620bcc07682c3017e1d7400782ef00ca1e2403681310b961d8408e81a3003a08c406b81eb0b3216542c982410ae900ae00b806d00b600ac03c80a30ee6033c0d78037074d00ae05f8124802f02fc00b806b001d005e0408017005602fc177807100b2027a040c0790057017403840178112005c038831f0f69005e05e80890102024c00b802b00d7018403840178102028c098807100b204840a3806b01220cd405280168127045403840918666051a044c0bf00b61e241778088810302fc040805b0f12)) (q (ReplayFast.packedGroup 4 0x64198822d0d860f9419783370daa1b1436b80010d91002600286cf000a1b4402686ca800b00140038009007e00dc01e8774800b001407b8009000e00fc01b803d038a005a004c007000a008400680110e7a010c07c822d009e0cc4197833700121c5438986e500021c0a004c021000e002400d8053005200c4017802a803700840088007008603e4116873d000a1b9c0278331065e0cdc393872900021c62008c2bf05790026021801b000e004400486de80370014006870b0e660adc0714011807a008c027833701761c6a004c01b007a0f42002c009000a00ec37d400580120044026800500761bf2002c009000e03e40028337006500160048011000e000c07c800501ea00f4011800d02761bc437086f5004a1abc00c809f01761b6a012c2a102060112008c009001a1bdc03a82c700690026010800d007e0024024803d00ae004437b821905820f94373872b0032009c07580408023015c004803d001a00fc01080390df2086416083e5059e1cac00c801b054a04640fe80250021015e004803d001a00fc010871f0df6086416083e500ae0b3c395801900360424152811903fa0046114801080ab1b2c36680390d9d010635d86b500721ada00bc00d00aa005c02c805d0206010402c804d0542016a02ec00d0e1e0134382405980ba) (q (ReplayFast.packedGroup 2 0x26010800d00120044388870505fe1c3a008c00d0e150026004811f0d961b4c01786ce80131bfc37d802f0ded00060068721000100160068075000a072402140018002003400e80290025001600280010052072a002c001003e00540288047053d00060068075007a013c0048005001a0154039804b01ea) (ReplayFast.packedGroup 1 0xa40298021002a092c000800f000600142e58761000e080c07e802d0012002c2b380d70b85)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12741 : (runProg 5 (evenMask 217) (s12741,get4 s12741 0) p12741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h79 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u95 (R u93 (R u79 Z1582 79) 93) 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s12741 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1976 u104 104),Z3882,(R (R Z5510 u87 87) u96 96)⟩,⟨Z472,(R (R (R Z2482 u104 104) u108 108) u111 111),Z4567,(R Z5782 u127 127)⟩,⟨(R u29 Z1044 29),Z2856,Z4987,Z7626⟩,⟨(R Z1628 u31 31),Z3470,(R Z5141 u96 96),(R Z1628 u31 31)⟩⟩,⟨⟨(R u65 Z66 65),(R Z2159 u44 44),(R Z4119 u127 127),(R (R Z5580 u87 87) u127 127)⟩,⟨Z508,(R u49 Z2532 49),(R Z4707 u127 127),(R (R Z6841 u44 44) u108 108)⟩,⟨Z1160,Z2999,Z5017,(R Z7747 u104 104)⟩,⟨Z1760,Z3591,Z5178,Z1760⟩⟩,⟨⟨(R u72 Z185 72),(R u45 Z2301 45),(R (R Z4278 u20 20) u84 84),(R (R Z5657 u91 91) u96 96)⟩,⟨(R u75 Z599 75),(R u113 Z2605 113),(R (R (R Z4941 u20 20) u84 84) u96 96),(R (R Z7017 u44 44) u108 108)⟩,⟨(R (R Z1354 u89 89) u94 94),(R u62 (R Z3181 u61 61) 62),(R (R (R Z5076 u20 20) u84 84) u91 91),(R (R Z1354 u89 89) u94 94)⟩,⟨Z1831,Z3718,(R (R (R Z5368 u20 20) u84 84) u96 96),Z1831⟩⟩,⟨⟨(R u72 Z289 72),(R u62 (R u45 Z2337 45) 62),(R (R Z4471 u91 91) u96 96),(R Z5718 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2763,(R Z4966 u87 87),(R (R Z7494 u44 44) u108 108)⟩,⟨(R u29 Z1469 29),(R u62 Z3279 62),(R Z5108 u87 87),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z3830,(R Z5444 u91 91),(R u109 (R u103 Z1912 103) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z2041,Z3886,(R (R Z5527 u87 87) u91 91)⟩,⟨Z488,(R u49 Z2505 49),Z4606,Z5807⟩,⟨Z1114,Z2875,(R Z4993 u91 91),Z7655⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3501,(R (R Z5147 u96 96) u127 127),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z70 65),(R Z2186 u108 108),Z4151,(R Z5599 u96 96)⟩,⟨(R u75 Z542 75),(R u113 Z2552 113),(R Z4907 u87 87),(R Z6862 u104 104)⟩,⟨Z1203,(R u124 Z3028 124),Z5025,(R (R Z7752 u44 44) u108 108)⟩,⟨Z1765,Z3614,(R Z5189 u127 127),Z1765⟩⟩,⟨⟨Z247,(R u109 Z2314 109),(R (R (R Z4310 u20 20) u84 84) u127 127),(R Z5666 u91 91)⟩,⟨Z671,(R u124 Z2665 124),(R (R (R Z4951 u20 20) u84 84) u127 127),(R (R (R Z7121 u44 44) u71 71) u108 108)⟩,⟨(R Z1359 u94 94),(R (R Z3233 u31 31) u61 61),(R Z5088 u87 87),(R Z1359 u94 94)⟩,⟨Z1854,Z3733,(R (R Z5385 u20 20) u84 84),Z1854⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R u109 Z2357 109),(R Z4499 u91 91),(R Z5732 u96 96)⟩,⟨Z883,Z2776,(R Z4970 u87 87),(R (R Z7532 u44 44) u108 108)⟩,⟨(R u29 Z1478 29),Z3325,(R (R Z5114 u87 87) u127 127),(R u29 Z1478 29)⟩,⟨Z1931,Z3861,(R Z5457 u96 96),Z1931⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z2084 45),(R Z4075 u91 91),(R (R Z5537 u87 87) u96 96)⟩,⟨Z498,(R u113 Z2512 113),Z4659,(R (R Z6001 u44 44) u108 108)⟩,⟨Z1120,Z2946,(R (R Z5001 u91 91) u127 127),(R (R Z7668 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3531,(R Z5156 u127 127),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u1 Z100 1),(R (R Z2211 u11 11) u44 44),Z4175,(R Z5604 u96 96)⟩,⟨(R u79 (R u75 Z551 75) 79),(R u113 Z2557 113),Z4911,Z6973⟩,⟨(R u72 Z1243 72),(R u124 Z3089 124),Z5042,(R (R Z7777 u44 44) u108 108)⟩,⟨(R u103 Z1809 103),Z3620,(R (R Z5322 u20 20) u84 84),(R u103 Z1809 103)⟩⟩,⟨⟨(R u72 Z276 72),Z2329,Z4351,(R Z5693 u91 91)⟩,⟨(R (R Z719 u77 77) u80 80),(R u113 Z2708 113),(R Z4955 u96 96),(R (R (R Z7152 u44 44) u71 71) u108 108)⟩,⟨(R (R Z1383 u11 11) u31 31),Z3264,Z5095,(R (R Z1383 u11 11) u31 31)⟩,⟨(R Z1868 u108 108),Z3756,(R (R Z5408 u20 20) u84 84),(R Z1868 u108 108)⟩⟩,⟨⟨(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),(R u109 Z2364 109),(R Z4531 u96 96),(R Z5738 u96 96)⟩,⟨Z927,(R Z2786 u126 126),(R Z4975 u87 87),(R (R Z7571 u44 44) u108 108)⟩,⟨(R u29 Z1503 29),Z3375,(R (R Z5127 u91 91) u96 96),(R u29 Z1503 29)⟩,⟨Z1943,Z3874,(R (R Z5463 u96 96) u127 127),Z1943⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2133,Z4095,(R Z5553 u87 87)⟩,⟨Z503,(R u113 Z2519 113),(R Z4691 u127 127),(R (R Z6573 u44 44) u108 108)⟩,⟨(R Z1144 u85 85),(R u124 Z2976 124),(R Z5006 u96 96),(R (R Z7690 u44 44) u108 108)⟩,⟨Z1749,Z3570,(R Z5164 u127 127),Z1749⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u75 Z2235 75),(R (R Z4262 u20 20) u84 84),(R Z5646 u127 127)⟩,⟨(R u16 Z576 16),(R u49 Z2588 49),Z4917,Z7004⟩,⟨Z1315,(R u124 (R Z3099 u108 108) 124),(R Z5050 u127 127),(R (R Z7826 u44 44) u108 108)⟩,⟨Z1822,Z3708,(R (R (R Z5358 u20 20) u84 84) u91 91),Z1822⟩⟩,⟨⟨(R u72 Z285 72),(R u45 Z2333 45),(R Z4427 u96 96),(R Z5711 u96 96)⟩,⟨(R u16 Z790 16),(R u62 Z2748 62),Z4960,(R Z7166 u71 71)⟩,⟨Z1419,Z3272,(R (R Z5103 u87 87) u91 91),Z1419⟩,⟨(R u45 Z1879 45),Z3763,(R Z5426 u87 87),(R u45 Z1879 45)⟩⟩,⟨⟨(R Z429 u11 11),(R u45 Z2394 45),(R Z4539 u96 96),(R (R Z5746 u96 96) u127 127)⟩,⟨(R Z959 u20 20),(R u103 Z2819 103),Z4981,(R (R Z7598 u44 44) u108 108)⟩,⟨(R u29 Z1508 29),Z3452,(R Z5133 u91 91),(R u29 Z1508 29)⟩,⟨(R Z1971 u104 104),Z3878,Z5476,(R Z1971 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),Z3883,(R Z5516 u87 87)⟩,⟨Z475,(R (R (R (R Z2483 u80 80) u104 104) u108 108) u111 111),(R Z4587 u127 127),Z5796⟩,⟨Z1107,Z2864,(R Z4990 u127 127),(R (R Z7636 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3488,(R Z5142 u96 96),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z67 65),Z2182,(R (R Z4126 u20 20) u84 84),(R (R Z5587 u91 91) u96 96)⟩,⟨Z509,(R u113 Z2549 113),(R Z4719 u127 127),Z6847⟩,⟨Z1167,Z3018,(R Z5020 u127 127),(R (R Z7748 u44 44) u108 108)⟩,⟨Z1761,Z3595,(R Z5182 u127 127),Z1761⟩⟩,⟨⟨(R Z191 u84 84),(R u45 Z2305 45),(R (R Z4290 u20 20) u84 84),(R (R Z5658 u91 91) u96 96)⟩,⟨(R (R Z617 u80 80) u108 108),(R u113 Z2613 113),(R (R Z4943 u20 20) u84 84),(R (R (R Z7088 u44 44) u71 71) u108 108)⟩,⟨(R (R Z1355 u89 89) u94 94),(R u62 (R Z3182 u61 61) 62),(R (R (R Z5077 u20 20) u84 84) u96 96),(R (R Z1355 u89 89) u94 94)⟩,⟨Z1834,Z3719,(R (R (R Z5369 u20 20) u84 84) u96 96),Z1834⟩⟩,⟨⟨Z290,(R u45 Z2338 45),(R Z4479 u91 91),(R Z5719 u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2764,(R (R Z4967 u87 87) u91 91),Z7503⟩,⟨(R u29 Z1470 29),(R u62 Z3280 62),(R Z5109 u87 87),(R u29 Z1470 29)⟩,⟨(R u109 Z1917 109),Z3850,(R Z5449 u91 91),(R u109 Z1917 109)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2042,Z4051,(R (R Z5533 u87 87) u96 96)⟩,⟨Z491,(R u113 Z2506 113),(R Z4619 u127 127),(R Z5810 u127 127)⟩,⟨Z1117,Z2884,(R Z4996 u91 91),(R (R (R Z7660 u44 44) u104 104) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3506,Z5148,(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z71 65),(R Z2188 u108 108),Z4155,(R Z5601 u96 96)⟩,⟨(R u79 (R u75 Z543 75) 79),(R u113 Z2554 113),Z4908,Z6873⟩,⟨Z1205,(R u124 Z3033 124),(R Z5028 u127 127),Z7758⟩,⟨(R u103 Z1796 103),Z3615,(R (R (R Z5316 u20 20) u84 84) u96 96),(R u103 Z1796 103)⟩⟩,⟨⟨Z267,(R u109 Z2315 109),(R Z4327 u96 96),(R Z5667 u91 91)⟩,⟨(R u16 Z682 16),(R u124 Z2668 124),(R Z4952 u87 87),(R (R (R Z7130 u44 44) u71 71) u108 108)⟩,⟨Z1362,(R (R Z3234 u31 31) u61 61),(R Z5090 u91 91),Z1362⟩,⟨Z1860,Z3735,(R (R Z5386 u20 20) u84 84),Z1860⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R u109 Z2359 109),(R Z4515 u96 96),(R Z5733 u96 96)⟩,⟨(R Z906 u20 20),Z2779,(R Z4972 u87 87),Z7534⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z3333,(R Z5116 u96 96),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨Z1936,Z3866,(R Z5458 u96 96),Z1936⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z2110 109),(R Z4079 u96 96),(R (R Z5538 u87 87) u96 96)⟩,⟨Z499,(R u113 Z2514 113),(R Z4671 u127 127),Z6485⟩,⟨Z1121,(R u62 Z2952 62),(R Z5002 u96 96),(R (R Z7670 u44 44) u108 108)⟩,⟨Z1723,Z3536,Z5158,Z1723⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z2212 u11 11) u44 44),(R Z4187 u127 127),(R (R Z5607 u96 96) u127 127)⟩,⟨(R u79 (R u75 Z556 75) 79),(R u113 Z2558 113),Z4912,(R Z6974 u104 104)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R u124 Z3091 124),Z5043,(R (R (R Z7797 u44 44) u104 104) u108 108)⟩,⟨Z1815,Z3675,(R (R (R Z5335 u20 20) u84 84) u87 87),Z1815⟩⟩,⟨⟨(R u72 Z277 72),(R u45 Z2330 45),Z4354,(R (R Z5701 u91 91) u127 127)⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R u113 Z2719 113),Z4956,(R (R (R Z7153 u44 44) u71 71) u108 108)⟩,⟨Z1413,(R u62 Z3266 62),Z5096,Z1413⟩,⟨(R (R Z1869 u104 104) u108 108),Z3758,(R (R (R Z5411 u20 20) u84 84) u127 127),(R (R Z1869 u104 104) u108 108)⟩⟩,⟨⟨(R (R (R u72 (R Z403 u71 71) 72) u80 80) u104 104),(R Z2381 u126 126),(R Z4534 u96 96),(R Z5739 u96 96)⟩,⟨(R Z932 u84 84),Z2787,(R (R Z4978 u87 87) u127 127),Z7576⟩,⟨(R u62 (R u29 Z1504 29) 62),Z3385,(R Z5128 u91 91),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z1945,Z3875,Z5464,Z1945⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2136,Z4099,(R Z5554 u87 87)⟩,⟨Z504,(R u113 Z2521 113),Z4694,(R (R Z6645 u44 44) u108 108)⟩,⟨(R (R Z1145 u85 85) u94 94),(R u124 Z2986 124),(R Z5008 u96 96),(R (R (R Z7705 u44 44) u104 104) u108 108)⟩,⟨Z1750,Z3575,Z5172,Z1750⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2236 u108 108) u111 111),(R (R (R Z4266 u20 20) u84 84) u91 91),(R (R Z5653 u91 91) u96 96)⟩,⟨(R u16 Z577 16),(R u49 Z2590 49),(R Z4920 u127 127),(R (R (R Z7009 u44 44) u104 104) u108 108)⟩,⟨Z1316,(R u124 (R Z3104 u108 108) 124),(R Z5053 u127 127),Z7845⟩,⟨Z1824,Z3710,(R (R (R Z5359 u20 20) u84 84) u91 91),Z1824⟩⟩,⟨⟨(R u72 Z286 72),(R u45 Z2334 45),Z4447,(R Z5712 u96 96)⟩,⟨(R u16 Z793 16),(R u62 Z2749 62),Z4961,(R (R Z7220 u44 44) u108 108)⟩,⟨Z1425,Z3273,(R (R Z5104 u87 87) u96 96),Z1425⟩,⟨(R u45 Z1880 45),Z3773,(R Z5432 u96 96),(R u45 Z1880 45)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z2435,(R (R Z4549 u96 96) u127 127),(R (R Z5749 u96 96) u127 127)⟩,⟨(R Z960 u20 20),(R (R Z2835 u87 87) u127 127),Z4982,(R (R (R Z7605 u44 44) u104 104) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3454,(R (R Z5137 u91 91) u127 127),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z1972 u104 104),Z3879,Z5494,(R Z1972 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z3884,(R (R (R Z5521 u87 87) u91 91) u96 96)⟩,⟨Z478,(R (R (R Z2484 u80 80) u108 108) u111 111),Z4599,Z5797⟩,⟨Z1108,Z2867,(R (R Z4991 u91 91) u96 96),(R (R Z7645 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3489,(R Z5143 u96 96),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u65 Z68 65),(R Z2183 u108 108),(R Z4143 u91 91),(R Z5588 u91 91)⟩,⟨Z511,(R u113 Z2550 113),(R (R Z4905 u20 20) u84 84),(R (R Z6849 u44 44) u108 108)⟩,⟨(R Z1170 u31 31),Z3019,Z5022,(R (R Z7749 u44 44) u108 108)⟩,⟨Z1762,Z3596,Z5183,Z1762⟩⟩,⟨⟨(R u1 Z195 1),(R u45 Z2306 45),(R (R Z4294 u20 20) u84 84),(R (R (R Z5662 u91 91) u96 96) u127 127)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u113 Z2614 113),(R (R Z4946 u20 20) u84 84),(R (R (R Z7100 u44 44) u71 71) u108 108)⟩,⟨(R (R Z1356 u89 89) u94 94),(R u62 (R Z3183 u61 61) 62),(R (R Z5082 u20 20) u84 84),(R (R Z1356 u89 89) u94 94)⟩,⟨Z1837,Z3722,(R (R (R (R Z5372 u20 20) u84 84) u96 96) u127 127),Z1837⟩⟩,⟨⟨Z293,(R u62 (R u45 Z2339 45) 62),(R Z4487 u91 91),(R Z5720 u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2772,(R (R Z4968 u87 87) u96 96),(R (R Z7505 u44 44) u108 108)⟩,⟨(R u29 Z1471 29),(R u124 Z3307 124),(R Z5110 u87 87),(R u29 Z1471 29)⟩,⟨Z1924,Z3854,(R Z5454 u96 96),Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2044,(R (R Z4058 u20 20) u84 84),(R (R Z5535 u87 87) u96 96)⟩,⟨Z496,(R u113 Z2507 113),Z4651,(R Z5856 u127 127)⟩,⟨Z1118,(R u49 Z2895 49),(R Z4997 u91 91),(R Z7662 u104 104)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3527,Z5152,(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨Z87,Z2189,Z4167,(R Z5602 u96 96)⟩,⟨(R u79 (R u75 Z545 75) 79),(R u113 Z2555 113),(R Z4909 u91 91),Z6950⟩,⟨Z1210,(R (R Z3051 u91 91) u127 127),Z5037,(R (R (R Z7769 u44 44) u104 104) u108 108)⟩,⟨(R u103 Z1798 103),Z3618,(R (R Z5318 u20 20) u84 84),(R u103 Z1798 103)⟩⟩,⟨⟨(R Z270 u8 8),(R u109 Z2322 109),Z4334,(R (R Z5671 u91 91) u127 127)⟩,⟨Z696,(R u124 Z2671 124),Z4953,(R (R (R Z7138 u44 44) u71 71) u108 108)⟩,⟨Z1369,(R (R Z3235 u31 31) u61 61),(R Z5091 u96 96),Z1369⟩,⟨(R (R Z1865 u104 104) u108 108),Z3737,(R (R Z5398 u20 20) u84 84),(R (R Z1865 u104 104) u108 108)⟩⟩,⟨⟨(R u72 Z391 72),(R u109 Z2360 109),(R Z4519 u96 96),(R Z5734 u96 96)⟩,⟨(R Z907 u20 20),(R Z2781 u126 126),(R Z4973 u87 87),(R (R (R Z7539 u44 44) u104 104) u108 108)⟩,⟨(R u29 Z1501 29),Z3337,Z5120,(R u29 Z1501 29)⟩,⟨Z1937,Z3868,(R Z5459 u96 96),Z1937⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z2115 109),Z4083,(R (R (R Z5541 u87 87) u96 96) u127 127)⟩,⟨Z501,(R u113 Z2515 113),Z4675,(R (R Z6505 u44 44) u108 108)⟩,⟨Z1133,(R u62 Z2965 62),(R Z5003 u96 96),(R (R Z7671 u44 44) u108 108)⟩,⟨Z1729,Z3540,Z5159,Z1729⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2214 u11 11) u44 44),(R (R Z4254 u20 20) u84 84),Z5612⟩,⟨(R (R u75 Z562 75) u91 91),Z2574,Z4915,(R (R Z6994 u44 44) u108 108)⟩,⟨(R u29 Z1255 29),(R u124 Z3093 124),(R Z5046 u127 127),(R (R (R Z7798 u44 44) u104 104) u108 108)⟩,⟨Z1819,Z3677,(R (R Z5347 u20 20) u84 84),Z1819⟩⟩,⟨⟨Z281,(R u45 Z2331 45),(R (R Z4379 u87 87) u96 96),(R Z5708 u96 96)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),(R (R Z2731 u85 85) u125 125),Z4957,(R (R (R Z7155 u44 44) u71 71) u108 108)⟩,⟨Z1414,(R u62 Z3267 62),(R Z5101 u127 127),Z1414⟩,⟨(R (R Z1870 u104 104) u108 108),Z3759,(R (R Z5420 u87 87) u96 96),(R (R Z1870 u104 104) u108 108)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u71 71) 72) u80 80) u104 104),(R u45 Z2383 45),(R Z4535 u96 96),(R (R Z5742 u96 96) u127 127)⟩,⟨(R Z933 u84 84),Z2796,(R Z4979 u91 91),(R (R Z7581 u44 44) u108 108)⟩,⟨(R u29 Z1505 29),Z3403,(R Z5129 u91 91),(R u29 Z1505 29)⟩,⟨Z1948,Z3876,Z5468,Z1948⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2157 u44 44),Z4103,(R Z5572 u87 87)⟩,⟨Z506,(R u49 Z2529 49),Z4696,(R (R Z6757 u44 44) u108 108)⟩,⟨(R (R Z1146 u85 85) u94 94),(R u124 Z2987 124),(R (R Z5011 u96 96) u127 127),(R (R Z7734 u44 44) u108 108)⟩,⟨Z1755,Z3579,Z5173,Z1755⟩⟩,⟨⟨(R u72 Z172 72),(R u45 Z2297 45),(R (R (R Z4270 u20 20) u84 84) u96 96),(R (R Z5654 u91 91) u96 96)⟩,⟨(R u16 Z582 16),(R u113 Z2602 113),(R (R (R Z4938 u20 20) u84 84) u87 87),(R Z7011 u104 104)⟩,⟨Z1322,(R u62 (R Z3179 u61 61) 62),(R (R Z5073 u20 20) u84 84),Z1322⟩,⟨Z1825,Z3715,(R (R (R Z5363 u20 20) u84 84) u96 96),Z1825⟩⟩,⟨⟨(R u72 Z287 72),(R u62 (R u45 Z2335 45) 62),Z4451,(R Z5713 u96 96)⟩,⟨(R u16 Z796 16),Z2750,Z4962,(R (R Z7241 u44 44) u108 108)⟩,⟨(R u124 Z1455 124),Z3274,(R Z5105 u87 87),(R u124 Z1455 124)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z3826,Z5438,(R u109 (R u103 Z1899 103) 109)⟩⟩,⟨⟨Z459,(R u16 Z2455 16),(R (R Z4550 u96 96) u127 127),Z5756⟩,⟨(R (R Z985 u84 84) u87 87),Z2840,Z4985,(R (R Z7612 u44 44) u108 108)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3456,(R Z5138 u96 96),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z1973 u104 104),Z3880,Z5499,(R Z1973 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),Z3885,(R (R Z5526 u87 87) u91 91)⟩,⟨Z486,(R (R (R (R Z2486 u80 80) u104 104) u108 108) u111 111),Z4603,Z5802⟩,⟨Z1111,Z2873,(R Z4992 u91 91),(R (R Z7653 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3491,(R Z5144 u96 96),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z69 65),(R Z2185 u108 108),(R Z4147 u96 96),(R Z5598 u96 96)⟩,⟨(R u79 (R u75 Z539 75) 79),(R u113 Z2551 113),Z4906,(R (R (R Z6856 u44 44) u104 104) u108 108)⟩,⟨Z1201,(R Z3023 u60 60),Z5023,(R (R Z7751 u44 44) u108 108)⟩,⟨Z1763,Z3613,(R Z5186 u127 127),Z1763⟩⟩,⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),(R (R u45 Z2312 45) u61 61),(R (R Z4295 u20 20) u84 84),(R Z5665 u91 91)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u113 Z2617 113),(R (R Z4947 u20 20) u84 84),(R Z7116 u71 71)⟩,⟨(R (R Z1358 u89 89) u94 94),(R Z3232 u61 61),(R (R Z5083 u20 20) u84 84),(R (R Z1358 u89 89) u94 94)⟩,⟨Z1848,Z3724,(R (R Z5377 u20 20) u84 84),Z1848⟩⟩,⟨⟨Z298,(R u109 Z2356 109),(R Z4495 u91 91),(R (R Z5724 u96 96) u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2773,(R Z4969 u87 87),(R (R Z7524 u44 44) u108 108)⟩,⟨(R u29 Z1477 29),(R (R (R Z3314 u96 96) u126 126) u127 127),(R Z5111 u87 87),(R u29 Z1477 29)⟩,⟨Z1925,Z3857,(R Z5455 u96 96),Z1925⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2047,Z4063,(R (R Z5536 u87 87) u96 96)⟩,⟨Z497,(R u113 Z2510 113),Z4655,(R Z5865 u127 127)⟩,⟨Z1119,(R (R Z2942 u89 89) u125 125),(R Z4998 u91 91),(R (R Z7667 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3528,Z5153,(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨Z88,(R Z2210 u44 44),Z4171,(R Z5603 u96 96)⟩,⟨(R u75 Z547 75),(R u113 Z2556 113),(R Z4910 u96 96),(R (R Z6964 u44 44) u108 108)⟩,⟨Z1216,(R u124 Z3083 124),Z5038,(R (R Z7776 u44 44) u108 108)⟩,⟨(R u103 Z1808 103),Z3619,(R (R Z5320 u20 20) u84 84),(R u103 Z1808 103)⟩⟩,⟨⟨(R u72 Z275 72),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z4347,(R Z5675 u91 91)⟩,⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z2677 u84 84),(R Z4954 u91 91),(R (R (R (R Z7145 u44 44) u71 71) u104 104) u108 108)⟩,⟨Z1375,(R (R Z3237 u31 31) u61 61),Z5093,Z1375⟩,⟨(R (R Z1866 u104 104) u108 108),Z3739,(R (R Z5403 u20 20) u84 84),(R (R Z1866 u104 104) u108 108)⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u80 80),(R u109 Z2362 109),(R Z4527 u96 96),(R (R Z5737 u96 96) u127 127)⟩,⟨Z926,(R Z2784 u126 126),(R Z4974 u87 87),(R (R Z7546 u44 44) u108 108)⟩,⟨(R u29 Z1502 29),Z3339,Z5122,(R u29 Z1502 29)⟩,⟨Z1940,Z3873,(R Z5460 u96 96),Z1940⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z2121 109),Z4087,(R Z5546 u87 87)⟩,⟨Z502,(R u113 Z2517 113),Z4679,(R (R Z6541 u44 44) u108 108)⟩,⟨(R (R Z1142 u85 85) u94 94),(R u124 Z2975 124),(R Z5005 u96 96),Z7681⟩,⟨Z1730,Z3566,Z5160,Z1730⟩⟩,⟨⟨(R u65 Z118 65),(R Z2215 u11 11),(R (R (R Z4258 u20 20) u84 84) u87 87),Z5643⟩,⟨Z565,(R u49 Z2579 49),Z4916,(R (R Z7002 u44 44) u108 108)⟩,⟨Z1307,(R u124 Z3096 124),Z5047,(R Z7807 u104 104)⟩,⟨Z1821,Z3707,(R (R (R Z5353 u20 20) u84 84) u91 91),Z1821⟩⟩,⟨⟨(R u72 Z284 72),(R u62 (R u45 Z2332 45) 62),(R Z4403 u87 87),(R Z5710 u96 96)⟩,⟨(R u16 Z789 16),Z2734,Z4959,(R (R (R Z7156 u44 44) u71 71) u108 108)⟩,⟨Z1416,(R u62 Z3268 62),(R Z5102 u87 87),Z1416⟩,⟨Z1871,Z3762,(R Z5425 u87 87),Z1871⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R u45 Z2385 45),(R Z4538 u96 96),(R Z5743 u96 96)⟩,⟨Z936,(R u103 Z2816 103),(R Z4980 u96 96),(R (R Z7590 u44 44) u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3451,(R Z5131 u91 91),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z1949,Z3877,(R Z5472 u127 127),Z1949⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2158 u44 44),Z4107,(R (R Z5576 u87 87) u127 127)⟩,⟨Z507,(R u49 Z2531 49),(R Z4706 u127 127),(R (R Z6832 u44 44) u108 108)⟩,⟨Z1154,(R u124 Z2988 124),Z5016,(R (R (R Z7741 u44 44) u104 104) u108 108)⟩,⟨Z1759,Z3589,(R Z5177 u127 127),Z1759⟩⟩,⟨⟨(R u72 Z178 72),(R u45 Z2299 45),(R (R Z4274 u20 20) u84 84),(R (R Z5656 u91 91) u96 96)⟩,⟨(R u75 Z593 75),(R u113 Z2604 113),(R (R (R Z4940 u20 20) u84 84) u91 91),(R (R Z7016 u44 44) u108 108)⟩,⟨Z1330,(R u62 (R Z3180 u61 61) 62),(R (R Z5075 u20 20) u84 84),Z1330⟩,⟨Z1830,Z3716,(R (R (R Z5364 u20 20) u84 84) u96 96),Z1830⟩⟩,⟨⟨(R u72 Z288 72),(R u45 Z2336 45),Z4455,(R (R Z5716 u96 96) u127 127)⟩,⟨(R u16 (R (R Z799 u8 8) u15 15) 16),(R u62 Z2754 62),(R Z4965 u127 127),(R (R (R Z7265 u44 44) u104 104) u108 108)⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R u62 Z3278 62),(R Z5106 u87 87),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z3827,(R (R Z5443 u91 91) u96 96),(R u109 (R u103 Z1911 103) 109)⟩⟩,⟨⟨Z471,(R Z2456 u44 44),(R (R Z4551 u96 96) u127 127),(R Z5760 u127 127)⟩,⟨(R (R Z986 u84 84) u91 91),Z2852,Z4986,(R (R Z7613 u44 44) u108 108)⟩,⟨(R u16 Z1618 16),Z3458,(R Z5139 u96 96),(R u16 Z1618 16)⟩,⟨(R Z1974 u104 104),Z3881,(R Z5502 u127 127),(R Z1974 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12741 ok12741)
